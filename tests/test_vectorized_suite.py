import networkx as nx
import numpy as np
import pytest

from experiments.algorithms import EdgeCorrectedKT
from experiments.problems import heterogeneous_absolute_data
from experiments.routing import all_pairs_shortest_path_routing, correction
from experiments.simulate import run_absolute_suite


@pytest.mark.parametrize("endowment", [0.3, 2.5])
def test_vectorized_absolute_suite_matches_sequential_protocol(
    endowment: float,
) -> None:
    number_of_nodes = 4
    horizon = 80
    seed = 11
    route = all_pairs_shortest_path_routing(nx.path_graph(number_of_nodes))
    result = run_absolute_suite(
        {"Path tree": route},
        number_of_nodes=number_of_nodes,
        horizon=horizon,
        seeds=[seed],
        endowment=endowment,
    )

    targets = heterogeneous_absolute_data(number_of_nodes, horizon, seed)
    comparator = float(np.median(targets))
    learner = EdgeCorrectedKT(route, endowment=endowment)
    sequential_regret = []
    sequential_auxiliary = []
    for offset in range(horizon):
        predictions = learner.predict()
        gradients = np.sign(predictions - targets[:, offset])
        network_loss = float(
            np.mean(np.abs(predictions[:, None] - targets[None, :, offset]))
        )
        comparator_loss = float(np.mean(np.abs(comparator - targets[:, offset])))
        sequential_regret.append(network_loss - comparator_loss)
        learner.update(gradients)
        sequential_auxiliary.append(learner.auxiliary_linear_loss(comparator))

    np.testing.assert_allclose(
        result.corrected_regret[0, 0], sequential_regret, rtol=1e-12, atol=1e-12
    )
    np.testing.assert_allclose(
        result.corrected_auxiliary[0, 0],
        sequential_auxiliary,
        rtol=1e-12,
        atol=1e-12,
    )
    assert np.min(result.corrected_gap) >= -1e-11


@pytest.mark.parametrize("endowment", [0.3, 2.5])
def test_vectorized_suite_matches_actual_wealth_recurrence(
    monkeypatch: pytest.MonkeyPatch, endowment: float
) -> None:
    targets = np.array(
        [
            [0.0, -1.0, -2.0, 1.0],
            [0.0, 1.0, 2.0, -1.0],
            [0.0, 2.0, 1.0, 2.0],
            [0.0, 3.0, -1.0, 3.0],
        ]
    )
    monkeypatch.setattr(
        "experiments.simulate.heterogeneous_absolute_data",
        lambda number_of_nodes, horizon, seed: targets * seed,
    )
    route = all_pairs_shortest_path_routing(nx.path_graph(4))
    result = run_absolute_suite(
        {"Path tree": route}, 4, targets.shape[1], seeds=[1, 2], endowment=endowment
    )
    scales = route.node_scales(1.0)

    for seed_index, seed in enumerate([1, 2]):
        current_targets = targets * seed
        comparator = float(np.median(current_targets))
        for algorithm in ["corrected", "independent", "centralized"]:
            local_scales = scales if algorithm == "corrected" else np.ones(4)
            wealth = endowment * local_scales / np.mean(local_scales)
            state = np.zeros(4)
            predictions = []
            regrets = []
            for offset in range(targets.shape[1]):
                base_action = state * wealth / (offset + 1)
                prediction = base_action / local_scales
                predictions.append(prediction)
                network_loss = np.mean(
                    np.abs(prediction[:, None] - current_targets[None, :, offset])
                )
                comparator_loss = np.mean(
                    np.abs(comparator - current_targets[:, offset])
                )
                regrets.append(network_loss - comparator_loss)
                feedback = np.sign(prediction - current_targets[:, offset])
                if algorithm == "corrected":
                    feedback = (feedback + correction(prediction, route)) / scales
                elif algorithm == "centralized":
                    feedback = np.full(4, np.mean(feedback))
                wealth -= feedback * base_action
                state -= feedback

            index = (seed_index, 0) if algorithm == "corrected" else seed_index
            for suffix, expected in [
                ("prediction_mean", np.mean(predictions, axis=1)),
                ("prediction_std", np.std(predictions, axis=1)),
                ("regret", regrets),
            ]:
                np.testing.assert_allclose(
                    getattr(result, f"{algorithm}_{suffix}")[index],
                    expected,
                    rtol=1e-12,
                    atol=1e-12,
                    err_msg=algorithm,
                )
