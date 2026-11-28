import networkx as nx
import numpy as np
import pandas as pd
import pytest

from experiments import simulate
from experiments.kt import kt_prediction
from experiments.make_all import _gossip_counterexample_table_text, _latex_number
from experiments.problems import precompute_gossip_kink_sequence
from experiments.routing import all_pairs_shortest_path_routing, correction
from experiments.simulate import run_fixed_gossip_counterexample


def test_adaptive_stress_uses_an_affine_low_loss_in_round_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    make_round = simulate.make_kink_round
    low_losses = []

    def record_round(predictions, **kwargs):
        problem = make_round(predictions, **kwargs)
        low_losses.append(problem.local_losses(np.array([1.0]))[problem.low_node, 0])
        return problem

    monkeypatch.setattr(simulate, "make_kink_round", record_round)
    routing = all_pairs_shortest_path_routing(nx.path_graph(2))

    simulate.run_kink_stress(routing, horizon=1)

    assert low_losses
    np.testing.assert_allclose(low_losses, -1 / 18)


def test_adaptive_stress_scores_corrected_kt_on_independent_kink() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(2))
    data = simulate.run_kink_stress(routing, horizon=2)
    corrected = data[data["algorithm"] == "Edge-corrected KT"].iloc[-1]

    high, low = 17 / 144, 1 / 144
    independent_kink = 1 / 36
    high_losses = -17 / 18 * (high + low)
    low_losses = -low / 18 - independent_kink / 18 + high - independent_kink
    assert corrected["network_regret"] == pytest.approx((high_losses + low_losses) / 4)


def test_one_gossip_step_state_formula_and_exponential_regret() -> None:
    matrix = np.array([[19.0 / 20.0, 1.0 / 20.0], [1.0 / 20.0, 19.0 / 20.0]])
    horizon = 300
    _, states, predictions = precompute_gossip_kink_sequence(horizon, matrix)
    times = np.arange(horizon, dtype=np.float64)
    mean = times / 2.0
    disagreement = 4.0 * (1.0 - (9.0 / 10.0) ** times)
    np.testing.assert_allclose(states[:, 0], mean + disagreement, rtol=1e-12)
    np.testing.assert_allclose(states[:, 1], mean - disagreement, rtol=1e-12)
    assert predictions[-1, 0] / predictions[-1, 1] > 70.0

    routing = all_pairs_shortest_path_routing(nx.path_graph(2))
    data = run_fixed_gossip_counterexample(routing, matrix, horizon=horizon)
    baseline = data[data["algorithm"] == "DECO-II/KT (one gossip step)"]
    assert baseline.iloc[-1]["cumulative_network_regret"] > 1e14
    assert baseline.iloc[-1]["cumulative_local_regret"] < -1e15
    assert baseline.iloc[-1]["state_spread_after_update"] < 8.01
    assert baseline.iloc[-1]["prediction_spread"] > 1e15


@pytest.mark.parametrize(
    "algorithm",
    [
        "Edge-corrected KT",
        "DECO-II/KT (one gossip step)",
        "Independent KT",
        "Centralized KT oracle",
    ],
)
def test_fixed_gossip_experiment_uses_potential_for_every_method(
    algorithm: str,
) -> None:
    matrix = np.array([[0.95, 0.05], [0.05, 0.95]])
    routing = all_pairs_shortest_path_routing(nx.path_graph(2))
    horizon = 12
    endowment = 2.5
    rounds, _, _ = precompute_gossip_kink_sequence(horizon, matrix, endowment=endowment)
    data = run_fixed_gossip_counterexample(
        routing, matrix, horizon=horizon, endowment=endowment
    )
    observed = data[data["algorithm"] == algorithm]
    scales = (
        routing.node_scales(1.0) if algorithm == "Edge-corrected KT" else np.ones(2)
    )
    node_endowments = endowment * scales / np.mean(scales)
    state = np.zeros(2)
    predictions = []
    regrets = []
    for round_index, problem in enumerate(rounds, start=1):
        action = np.array(
            [
                kt_prediction(round_index, state[node], node_endowments[node])
                for node in range(2)
            ]
        )
        prediction = action / scales
        predictions.append(prediction)
        regrets.append(
            np.mean(problem.local_losses(prediction))
            - np.mean(problem.local_losses(np.zeros(1)))
        )
        feedback = problem.subgradients_at(prediction)
        if algorithm == "Edge-corrected KT":
            state -= (feedback + correction(prediction, routing)) / scales
        elif algorithm == "DECO-II/KT (one gossip step)":
            state = matrix @ (state - feedback)
        elif algorithm == "Centralized KT oracle":
            state -= np.mean(feedback)
        else:
            state -= feedback

    for column, expected in [
        ("prediction_min", np.min(predictions, axis=1)),
        ("prediction_max", np.max(predictions, axis=1)),
        ("network_regret", regrets),
        ("cumulative_network_regret", np.cumsum(regrets)),
    ]:
        np.testing.assert_allclose(
            observed[column], expected, rtol=1e-12, atol=1e-12, err_msg=algorithm
        )


def test_no_graph_uniform_finite_gossip_steps_family() -> None:
    for gossip_steps in range(1, 12):
        eigenvalue = (9.0 / 10.0) ** (1.0 / gossip_steps)
        edge_weight = (1.0 - eigenvalue) / 2.0
        matrix = np.array(
            [[1.0 - edge_weight, edge_weight], [edge_weight, 1.0 - edge_weight]]
        )
        effective = np.linalg.matrix_power(matrix, gossip_steps)
        vector = np.array([1.0, -1.0])
        np.testing.assert_allclose(effective @ vector, 0.9 * vector, atol=1e-12)


def test_gossip_table_omits_communication_column() -> None:
    terminal = pd.DataFrame(
        {
            "algorithm": [
                "Edge-corrected KT",
                "DECO-II/KT (one gossip step)",
                "Independent KT",
                "Centralized KT oracle",
            ],
            "cumulative_network_regret": [1.0, 2.0, 3.0, 4.0],
            "cumulative_local_regret": [1.0, 2.0, 3.0, 4.0],
            "prediction_spread": [1.0, 2.0, 3.0, 0.0],
        }
    )

    text = _gossip_counterexample_table_text(terminal)

    assert r"\begin{tabular}{@{}lrrr@{}}" in text
    assert "Directed scalars" not in text
    assert "Edge-corrected KT & $1.000$ & $1.000$ & $1.000$" in text


def test_gossip_table_uses_math_minus_for_ordinary_negative_values() -> None:
    assert _latex_number(-1161.311) == "$-1161.311$"
    assert _latex_number(0.0) == "$0$"
