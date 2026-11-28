from __future__ import annotations

import networkx as nx
import numpy as np

from experiments.algorithms import (
    EdgeCorrectedKT,
    EdgeCorrectedScalar,
    VectorEdgeCorrected,
    VectorEdgeCorrectedKT,
)
from experiments.online_linear import RadialKTLearner, ScalarKTLearner
from experiments.routing import (
    all_pairs_shortest_path_routing,
    correction,
    vector_correction,
)


class RecordingScalarLearner:
    def __init__(self, action: float) -> None:
        self.action = action
        self.feedback: list[float] = []

    def predict(self) -> float:
        return self.action

    def update(self, feedback: float) -> None:
        self.feedback.append(feedback)


class RecordingVectorLearner:
    def __init__(self, action: np.ndarray) -> None:
        self.dimension = int(action.size)
        self.action = action.astype(np.float64, copy=True)
        self.feedback: list[np.ndarray] = []

    def predict(self) -> np.ndarray:
        return self.action.copy()

    def update(self, feedback: np.ndarray) -> None:
        self.feedback.append(np.asarray(feedback, dtype=np.float64).copy())


def test_scalar_wrapper_is_base_learner_agnostic() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(3))
    actions = iter([2.0, -1.0, 0.5])
    gradient_bound = 2.5
    learner = EdgeCorrectedScalar(
        routing,
        learner_factory=lambda: RecordingScalarLearner(next(actions)),
        gradient_bound=gradient_bound,
    )
    predictions = learner.predict()
    expected_scales = routing.node_scales(gradient_bound)
    np.testing.assert_allclose(
        predictions,
        np.asarray([2.0, -1.0, 0.5]) / expected_scales,
    )
    gradients = np.asarray([0.25, -0.5, 0.75])
    expected = (
        gradients + gradient_bound * correction(predictions, routing)
    ) / expected_scales
    learner.update(gradients)
    observed = np.asarray(
        [local.feedback[-1] for local in learner.local_learners],
        dtype=np.float64,
    )
    np.testing.assert_allclose(observed, expected)


def test_kt_uses_proportional_node_endowments() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(4))
    concrete = EdgeCorrectedKT(routing, endowment=2.0)
    expected_endowments = 2.0 * concrete.local_scales / concrete.average_scale
    np.testing.assert_allclose(concrete.node_endowments, expected_endowments)
    assert np.isclose(np.mean(concrete.node_endowments), 2.0)

    endowments = iter(expected_endowments)
    generic = EdgeCorrectedScalar(
        routing,
        learner_factory=lambda: ScalarKTLearner(float(next(endowments))),
    )
    gradient_sequence = [
        np.asarray([0.2, -0.4, 0.8, -0.1]),
        np.asarray([-0.5, 0.3, -0.2, 0.6]),
        np.asarray([0.1, 0.1, -0.7, 0.4]),
    ]
    for gradients in gradient_sequence:
        np.testing.assert_allclose(generic.predict(), concrete.predict())
        generic.update(gradients)
        concrete.update(gradients)
        np.testing.assert_allclose(generic.last_feedback, concrete.last_feedback)


def test_vector_wrapper_is_base_learner_agnostic() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(3))
    actions = iter(
        [
            np.asarray([1.0, 0.0]),
            np.asarray([-0.5, 0.5]),
            np.asarray([0.0, -1.0]),
        ]
    )
    gradient_bound = 1.7
    learner = VectorEdgeCorrected(
        routing,
        dimension=2,
        learner_factory=lambda: RecordingVectorLearner(next(actions)),
        gradient_bound=gradient_bound,
    )
    predictions = learner.predict()
    gradients = np.asarray([[0.2, 0.1], [-0.3, 0.4], [0.1, -0.2]])
    expected = (
        gradients + gradient_bound * vector_correction(predictions, routing)
    ) / learner.local_scales[:, None]
    learner.update(gradients)
    observed = np.stack([local.feedback[-1] for local in learner.local_learners])
    np.testing.assert_allclose(observed, expected)


def test_radial_kt_uses_proportional_node_endowments() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(3))
    learner = VectorEdgeCorrectedKT(routing, dimension=2, endowment=3.0)
    expected = 3.0 * learner.local_scales / learner.average_scale
    np.testing.assert_allclose(learner.node_endowments, expected)
    assert all(isinstance(local, RadialKTLearner) for local in learner.local_learners)
    predictions = learner.predict()
    assert predictions.shape == (3, 2)
    learner.update(np.asarray([[0.2, 0.0], [0.0, -0.3], [0.1, 0.1]]))
    assert np.max(np.linalg.norm(learner.last_feedback, axis=1)) <= 1.0 + 1e-12
