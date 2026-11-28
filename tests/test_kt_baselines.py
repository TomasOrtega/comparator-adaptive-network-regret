import numpy as np
import pytest

from experiments.algorithms import (
    CentralizedKT,
    IndependentKT,
    VectorCentralizedKT,
    VectorIndependentKT,
)


@pytest.mark.parametrize("centralized", [False, True])
def test_scalar_baselines_bet_accumulated_wealth(centralized: bool) -> None:
    learner_type = CentralizedKT if centralized else IndependentKT
    learner = learner_type(2, endowment=2.0)
    state = np.zeros(1 if centralized else 2)
    wealth = np.full_like(state, 2.0)
    sequence = [[0.5, -0.25], [-0.2, 0.4], [0.8, -0.6], [0.0, 0.3]]
    for round_index, gradients in enumerate(sequence, start=1):
        expected = (state / round_index) * wealth
        predictions = learner.predict()
        np.testing.assert_allclose(predictions, np.broadcast_to(expected, (2,)))
        feedback = np.asarray(gradients)
        if centralized:
            feedback = np.asarray([np.mean(feedback)])
        wealth -= feedback * expected
        state -= feedback
        learner.update(gradients)
        np.testing.assert_allclose(learner.wealth, wealth.squeeze())


@pytest.mark.parametrize("centralized", [False, True])
def test_vector_baselines_use_one_wealth_per_model(centralized: bool) -> None:
    learner_type = VectorCentralizedKT if centralized else VectorIndependentKT
    learner = learner_type(2, dimension=2, endowment=3.0)
    state = np.zeros((1 if centralized else 2, 2))
    wealth = np.full(state.shape[0], 3.0)
    sequence = [
        [[0.5, 0.0], [0.0, -0.25]],
        [[0.0, -0.8], [0.3, 0.0]],
        [[0.6, 0.2], [-0.4, 0.5]],
        [[0.0, 0.0], [0.1, 0.1]],
    ]
    for round_index, gradients in enumerate(sequence, start=1):
        expected = (state / round_index) * wealth[:, None]
        predictions = learner.predict()
        np.testing.assert_allclose(predictions, np.broadcast_to(expected, (2, 2)))
        feedback = np.asarray(gradients)
        if centralized:
            feedback = np.mean(feedback, axis=0, keepdims=True)
        wealth -= np.sum(feedback * expected, axis=1)
        state -= feedback
        learner.update(gradients)
        np.testing.assert_allclose(learner.wealth, wealth.squeeze())
