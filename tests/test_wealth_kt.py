import numpy as np
import pytest

from experiments.online_linear import RadialKTLearner, ScalarKTLearner


def test_scalar_kt_bets_actual_wealth_after_fractional_feedback() -> None:
    learner = ScalarKTLearner()
    predictions = []
    for feedback in [-0.5, -0.5, 0.25]:
        predictions.append(learner.predict())
        learner.update(feedback)

    np.testing.assert_allclose(predictions, [0.0, 0.25, 0.375])
    assert learner.wealth == pytest.approx(1.03125)


def test_radial_kt_bets_actual_wealth_after_noncollinear_feedback() -> None:
    learner = RadialKTLearner(dimension=2)
    predictions = []
    for feedback in [[-1.0, 0.0], [0.0, -1.0], [0.5, 0.5]]:
        predictions.append(learner.predict())
        learner.update(feedback)

    np.testing.assert_allclose(
        predictions, [[0.0, 0.0], [0.5, 0.0], [1.0 / 3.0, 1.0 / 3.0]]
    )
    assert learner.wealth == pytest.approx(2.0 / 3.0)


@pytest.mark.parametrize("dimension", [1, 3])
def test_kt_wealth_accounts_for_losses_and_scales_with_endowment(
    dimension: int,
) -> None:
    initial_wealth = 2.5
    scale = 4.0
    if dimension == 1:
        learner = ScalarKTLearner(endowment=initial_wealth)
        scaled = ScalarKTLearner(endowment=scale * initial_wealth)
    else:
        learner = RadialKTLearner(dimension, endowment=initial_wealth)
        scaled = RadialKTLearner(dimension, endowment=scale * initial_wealth)

    rng = np.random.default_rng(81)
    cumulative_loss = 0.0
    for round_index in range(1, 31):
        prediction = learner.predict()
        np.testing.assert_allclose(
            prediction, learner.state * learner.wealth / round_index
        )
        np.testing.assert_allclose(scaled.predict(), scale * prediction)
        if dimension == 1:
            feedback = float(rng.uniform(-1.0, 1.0))
        else:
            feedback = rng.normal(size=dimension)
            feedback *= rng.uniform() / np.linalg.norm(feedback)
        cumulative_loss += float(np.sum(feedback * prediction))
        learner.update(feedback)
        scaled.update(feedback)
        assert learner.wealth == pytest.approx(initial_wealth - cumulative_loss)
        assert learner.wealth > 0.0
        assert scaled.wealth == pytest.approx(scale * learner.wealth)
