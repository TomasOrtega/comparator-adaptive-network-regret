"""Decentralized wrappers and comparison learners used in the experiments."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

import numpy as np
from numpy.typing import ArrayLike, NDArray

from .kt import kt_prediction, kt_radial_prediction
from .online_linear import (
    RadialKTLearner,
    ScalarKTLearner,
    ScalarOnlineLinearLearner,
    VectorOnlineLinearLearner,
)
from .routing import RoutingData, correction, vector_correction

FloatArray = NDArray[np.float64]


@dataclass
class EdgeCorrectedScalar:
    """Graph-TV wrapper around arbitrary scalar online linear learners."""

    routing: RoutingData
    learner_factory: Callable[[], ScalarOnlineLinearLearner]
    gradient_bound: float = 1.0

    def __post_init__(self) -> None:
        self.gradient_bound = float(self.gradient_bound)
        if not np.isfinite(self.gradient_bound) or self.gradient_bound <= 0.0:
            raise ValueError("gradient_bound must be positive and finite")
        self.number_of_nodes = self.routing.graph.number_of_nodes()
        self.local_scales = self.routing.node_scales(self.gradient_bound)
        self.average_scale = float(np.mean(self.local_scales))
        self.max_scale = float(np.max(self.local_scales))
        self.local_learners = [
            self.learner_factory() for _ in range(self.number_of_nodes)
        ]
        if not all(
            isinstance(learner, ScalarOnlineLinearLearner)
            for learner in self.local_learners
        ):
            raise TypeError(
                "learner_factory must return scalar predict/update learners"
            )
        self.round_index = 0
        self.last_base_action = np.zeros(self.number_of_nodes, dtype=np.float64)
        self.last_prediction = np.zeros(self.number_of_nodes, dtype=np.float64)
        self.last_correction = np.zeros(self.number_of_nodes, dtype=np.float64)
        self.last_feedback = np.zeros(self.number_of_nodes, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_base_action = np.asarray(
            [learner.predict() for learner in self.local_learners],
            dtype=np.float64,
        )
        if self.last_base_action.shape != (self.number_of_nodes,):
            raise RuntimeError("scalar base learner returned an invalid action")
        self.last_prediction = self.last_base_action / self.local_scales
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != (self.number_of_nodes,):
            raise ValueError("gradient shape mismatch")
        if np.any(np.abs(gradients) > self.gradient_bound + 1e-12):
            raise ValueError("local subgradients exceed gradient_bound")
        self.last_correction = self.gradient_bound * correction(
            self.last_prediction, self.routing
        )
        self.last_feedback = (gradients + self.last_correction) / self.local_scales
        if np.any(np.abs(self.last_feedback) > 1.0 + 1e-10):
            raise RuntimeError("normalized augmented feedback left [-1, 1]")
        for learner, feedback in zip(
            self.local_learners, self.last_feedback, strict=True
        ):
            learner.update(float(feedback))

    def auxiliary_linear_loss(self, comparator: float) -> float:
        return float(
            np.mean(
                self.last_feedback
                * (self.last_base_action - self.local_scales * comparator)
            )
        )


class EdgeCorrectedKT(EdgeCorrectedScalar):
    """Locally scaled scalar KT, wealth-based by default.

    Set ``potential_based=True`` to use potential-based KT.
    """

    def __init__(
        self,
        routing: RoutingData,
        endowment: float = 1.0,
        gradient_bound: float = 1.0,
        *,
        potential_based: bool = False,
    ) -> None:
        self.endowment = float(endowment)
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        super().__init__(
            routing=routing,
            learner_factory=lambda: ScalarKTLearner(
                self.endowment, potential_based=potential_based
            ),
            gradient_bound=gradient_bound,
        )
        self.node_endowments = self.endowment * self.local_scales / self.average_scale
        self.local_learners = [
            ScalarKTLearner(float(node_endowment), potential_based=potential_based)
            for node_endowment in self.node_endowments
        ]

    @property
    def state(self) -> FloatArray:
        """Expose KT states for counterexample diagnostics only."""
        return np.asarray(
            [getattr(learner, "state") for learner in self.local_learners],
            dtype=np.float64,
        )


@dataclass
class IndependentKT:
    """Independent scalar KT bettors, wealth-based by default.

    Set ``potential_based=True`` to use potential-based KT.
    """

    number_of_nodes: int
    endowment: float = 1.0
    potential_based: bool = False

    def __post_init__(self) -> None:
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        self.state = np.zeros(self.number_of_nodes, dtype=np.float64)
        self.wealth = np.full(self.number_of_nodes, self.endowment, dtype=np.float64)
        self.round_index = 0
        self.last_prediction = np.zeros(self.number_of_nodes, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        if self.potential_based:
            self.last_prediction = kt_prediction(
                self.round_index, self.state, self.endowment
            )
        else:
            self.last_prediction = (self.state / self.round_index) * self.wealth
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != (self.number_of_nodes,):
            raise ValueError("gradient shape mismatch")
        if not np.all(np.isfinite(gradients)) or np.any(
            np.abs(gradients) > 1.0 + 1e-12
        ):
            raise ValueError("local subgradients must be finite and in [-1, 1]")
        self.wealth -= gradients * self.last_prediction
        self.state -= gradients


@dataclass
class CentralizedKT:
    """KT on the average local subgradient, wealth-based by default.

    Set ``potential_based=True`` to use potential-based KT.
    """

    number_of_nodes: int
    endowment: float = 1.0
    potential_based: bool = False

    def __post_init__(self) -> None:
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        self.state = 0.0
        self.wealth = float(self.endowment)
        self.round_index = 0
        self.last_prediction = 0.0

    def predict(self) -> FloatArray:
        self.round_index += 1
        if self.potential_based:
            value = float(kt_prediction(self.round_index, self.state, self.endowment))
        else:
            value = (self.state / self.round_index) * self.wealth
        self.last_prediction = value
        return np.full(self.number_of_nodes, value, dtype=np.float64)

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != (self.number_of_nodes,):
            raise ValueError("gradient shape mismatch")
        if not np.all(np.isfinite(gradients)) or np.any(
            np.abs(gradients) > 1.0 + 1e-12
        ):
            raise ValueError("local subgradients must be finite and in [-1, 1]")
        feedback = float(np.mean(gradients))
        self.wealth -= feedback * self.last_prediction
        self.state -= feedback


@dataclass
class GossipKT:
    """Potential-based DECO-II/KT with a fixed number of gossip steps."""

    mixing_matrix: FloatArray
    gossip_steps: int = 1
    endowment: float = 1.0

    def __post_init__(self) -> None:
        matrix = np.asarray(self.mixing_matrix, dtype=np.float64)
        if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
            raise ValueError("mixing_matrix must be square")
        if self.gossip_steps < 1:
            raise ValueError("gossip_steps must be positive")
        if np.any(matrix < -1e-14):
            raise ValueError("mixing_matrix must be nonnegative")
        if not np.allclose(np.sum(matrix, axis=0), 1.0, atol=1e-12):
            raise ValueError("mixing_matrix must be column stochastic")
        if not np.allclose(np.sum(matrix, axis=1), 1.0, atol=1e-12):
            raise ValueError("mixing_matrix must be row stochastic")
        self.mixing_matrix = matrix
        self.effective_matrix = np.linalg.matrix_power(matrix, self.gossip_steps)
        self.number_of_nodes = matrix.shape[0]
        self.state = np.zeros(self.number_of_nodes, dtype=np.float64)
        self.round_index = 0
        self.last_prediction = np.zeros(self.number_of_nodes, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_prediction = kt_prediction(
            self.round_index, self.state, self.endowment
        )
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != (self.number_of_nodes,):
            raise ValueError("gradient shape mismatch")
        if np.any(np.abs(gradients) > 1.0 + 1e-12):
            raise ValueError("local subgradients must be in [-1, 1]")
        self.state = self.effective_matrix @ (self.state - gradients)


# Vector wrappers expose the Hilbert-space form of the same black-box reduction.


@dataclass
class VectorEdgeCorrected:
    """Graph-TV wrapper around arbitrary Euclidean online linear learners."""

    routing: RoutingData
    dimension: int
    learner_factory: Callable[[], VectorOnlineLinearLearner]
    gradient_bound: float = 1.0

    def __post_init__(self) -> None:
        if self.dimension < 1:
            raise ValueError("dimension must be positive")
        self.gradient_bound = float(self.gradient_bound)
        if not np.isfinite(self.gradient_bound) or self.gradient_bound <= 0.0:
            raise ValueError("gradient_bound must be positive and finite")
        self.number_of_nodes = self.routing.graph.number_of_nodes()
        self.local_scales = self.routing.node_scales(self.gradient_bound)
        self.average_scale = float(np.mean(self.local_scales))
        self.max_scale = float(np.max(self.local_scales))
        self.local_learners = [
            self.learner_factory() for _ in range(self.number_of_nodes)
        ]
        if not all(
            isinstance(learner, VectorOnlineLinearLearner)
            for learner in self.local_learners
        ):
            raise TypeError(
                "learner_factory must return vector predict/update learners"
            )
        if any(learner.dimension != self.dimension for learner in self.local_learners):
            raise ValueError("vector base learner dimension mismatch")
        self.round_index = 0
        shape = (self.number_of_nodes, self.dimension)
        self.last_base_action = np.zeros(shape, dtype=np.float64)
        self.last_prediction = np.zeros(shape, dtype=np.float64)
        self.last_correction = np.zeros(shape, dtype=np.float64)
        self.last_feedback = np.zeros(shape, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_base_action = np.stack(
            [learner.predict() for learner in self.local_learners]
        ).astype(np.float64, copy=False)
        expected = (self.number_of_nodes, self.dimension)
        if self.last_base_action.shape != expected:
            raise RuntimeError("vector base learner returned an invalid action")
        self.last_prediction = self.last_base_action / self.local_scales[:, None]
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        expected = (self.number_of_nodes, self.dimension)
        if gradients.shape != expected:
            raise ValueError(f"gradient shape mismatch: expected {expected}")
        if np.any(np.linalg.norm(gradients, axis=1) > self.gradient_bound + 1e-10):
            raise ValueError("local subgradient norms exceed gradient_bound")
        self.last_correction = self.gradient_bound * vector_correction(
            self.last_prediction, self.routing
        )
        self.last_feedback = (gradients + self.last_correction) / self.local_scales[
            :, None
        ]
        if np.any(np.linalg.norm(self.last_feedback, axis=1) > 1.0 + 1e-9):
            raise RuntimeError("normalized augmented feedback left the unit ball")
        for learner, feedback in zip(
            self.local_learners, self.last_feedback, strict=True
        ):
            learner.update(feedback)

    def auxiliary_linear_loss(self, comparator: ArrayLike) -> float:
        value = np.asarray(comparator, dtype=np.float64)
        if value.shape != (self.dimension,):
            raise ValueError("comparator shape mismatch")
        centered = self.last_base_action - self.local_scales[:, None] * value
        return float(np.mean(np.sum(self.last_feedback * centered, axis=1)))


class VectorEdgeCorrectedKT(VectorEdgeCorrected):
    """Locally scaled wealth-based radial KT."""

    def __init__(
        self,
        routing: RoutingData,
        dimension: int,
        endowment: float = 1.0,
        gradient_bound: float = 1.0,
    ) -> None:
        self.endowment = float(endowment)
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        super().__init__(
            routing=routing,
            dimension=dimension,
            learner_factory=lambda: RadialKTLearner(
                dimension=dimension,
                endowment=self.endowment,
            ),
            gradient_bound=gradient_bound,
        )
        self.node_endowments = self.endowment * self.local_scales / self.average_scale
        self.local_learners = [
            RadialKTLearner(
                dimension=dimension,
                endowment=float(node_endowment),
            )
            for node_endowment in self.node_endowments
        ]

    @property
    def state(self) -> FloatArray:
        """Expose KT states for diagnostics only."""
        return np.stack(
            [np.asarray(getattr(learner, "state")) for learner in self.local_learners]
        )


@dataclass
class VectorIndependentKT:
    """Independent wealth-based radial KT bettors."""

    number_of_nodes: int
    dimension: int
    endowment: float = 1.0

    def __post_init__(self) -> None:
        if self.number_of_nodes < 1 or self.dimension < 1:
            raise ValueError("invalid dimensions")
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        self.state = np.zeros((self.number_of_nodes, self.dimension), dtype=np.float64)
        self.wealth = np.full(self.number_of_nodes, self.endowment, dtype=np.float64)
        self.round_index = 0
        self.last_prediction = np.zeros_like(self.state)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_prediction = (self.state / self.round_index) * self.wealth[:, None]
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != self.state.shape:
            raise ValueError("gradient shape mismatch")
        if not np.all(np.isfinite(gradients)) or np.any(
            np.linalg.norm(gradients, axis=1) > 1.0 + 1e-10
        ):
            raise ValueError("local subgradients must be finite with norms at most one")
        self.wealth -= np.sum(gradients * self.last_prediction, axis=1)
        self.state -= gradients


@dataclass
class VectorGossipKT:
    """Potential-based radial DECO-II/KT with state averaging."""

    mixing_matrix: FloatArray
    dimension: int
    gossip_steps: int = 1
    endowment: float = 1.0

    def __post_init__(self) -> None:
        matrix = np.asarray(self.mixing_matrix, dtype=np.float64)
        if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
            raise ValueError("mixing_matrix must be square")
        if self.dimension < 1 or self.gossip_steps < 1:
            raise ValueError("invalid algorithm parameters")
        if np.any(matrix < -1e-14):
            raise ValueError("mixing_matrix must be nonnegative")
        if not np.allclose(np.sum(matrix, axis=0), 1.0, atol=1e-12):
            raise ValueError("mixing_matrix must be column stochastic")
        if not np.allclose(np.sum(matrix, axis=1), 1.0, atol=1e-12):
            raise ValueError("mixing_matrix must be row stochastic")
        self.mixing_matrix = matrix
        self.effective_matrix = np.linalg.matrix_power(matrix, self.gossip_steps)
        self.number_of_nodes = matrix.shape[0]
        self.state = np.zeros((self.number_of_nodes, self.dimension), dtype=np.float64)
        self.round_index = 0
        self.last_prediction = np.zeros_like(self.state)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_prediction = kt_radial_prediction(
            self.round_index, self.state, self.endowment
        )
        return self.last_prediction.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != self.state.shape:
            raise ValueError("gradient shape mismatch")
        if np.any(np.linalg.norm(gradients, axis=1) > 1.0 + 1e-10):
            raise ValueError("local subgradient norms must be at most one")
        self.state = self.effective_matrix @ (self.state - gradients)


@dataclass
class VectorCentralizedKT:
    """Wealth-based radial KT with shared wealth and averaged subgradients."""

    number_of_nodes: int
    dimension: int
    endowment: float = 1.0

    def __post_init__(self) -> None:
        if self.number_of_nodes < 1 or self.dimension < 1:
            raise ValueError("invalid dimensions")
        if not np.isfinite(self.endowment) or self.endowment <= 0.0:
            raise ValueError("endowment must be positive and finite")
        self.state = np.zeros(self.dimension, dtype=np.float64)
        self.wealth = float(self.endowment)
        self.round_index = 0
        self.last_prediction = np.zeros(self.dimension, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_prediction = (self.state / self.round_index) * self.wealth
        return np.repeat(self.last_prediction[None, :], self.number_of_nodes, axis=0)

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        expected = (self.number_of_nodes, self.dimension)
        if gradients.shape != expected:
            raise ValueError("gradient shape mismatch")
        if not np.all(np.isfinite(gradients)) or np.any(
            np.linalg.norm(gradients, axis=1) > 1.0 + 1e-10
        ):
            raise ValueError("local subgradients must be finite with norms at most one")
        feedback = np.mean(gradients, axis=0)
        self.wealth -= float(np.dot(feedback, self.last_prediction))
        self.state -= feedback


@dataclass
class DecentralizedOGD:
    mixing_matrix: FloatArray
    dimension: int
    initial_step: float = 1.0
    gossip_steps: int = 1

    def __post_init__(self) -> None:
        matrix = np.asarray(self.mixing_matrix, dtype=np.float64)
        if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
            raise ValueError("mixing_matrix must be square")
        if self.dimension < 1 or self.initial_step <= 0 or self.gossip_steps < 1:
            raise ValueError("invalid algorithm parameters")
        self.mixing_matrix = matrix
        self.effective_matrix = np.linalg.matrix_power(matrix, self.gossip_steps)
        self.number_of_nodes = matrix.shape[0]
        self.action = np.zeros((self.number_of_nodes, self.dimension), dtype=np.float64)
        self.round_index = 0

    def predict(self) -> FloatArray:
        self.round_index += 1
        return self.action.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != self.action.shape:
            raise ValueError("gradient shape mismatch")
        step = self.initial_step / np.sqrt(float(self.round_index))
        self.action = self.effective_matrix @ (self.action - step * gradients)


@dataclass
class DecentralizedAdaGrad:
    mixing_matrix: FloatArray
    dimension: int
    initial_step: float = 1.0
    gossip_steps: int = 1
    stabilizer: float = 1e-8

    def __post_init__(self) -> None:
        matrix = np.asarray(self.mixing_matrix, dtype=np.float64)
        if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
            raise ValueError("mixing_matrix must be square")
        if self.dimension < 1 or self.initial_step <= 0 or self.gossip_steps < 1:
            raise ValueError("invalid algorithm parameters")
        self.mixing_matrix = matrix
        self.effective_matrix = np.linalg.matrix_power(matrix, self.gossip_steps)
        self.number_of_nodes = matrix.shape[0]
        self.action = np.zeros((self.number_of_nodes, self.dimension), dtype=np.float64)
        self.accumulated_squared_gradient = np.zeros_like(self.action)

    def predict(self) -> FloatArray:
        return self.action.copy()

    def update(self, local_subgradients: ArrayLike) -> None:
        gradients = np.asarray(local_subgradients, dtype=np.float64)
        if gradients.shape != self.action.shape:
            raise ValueError("gradient shape mismatch")
        self.accumulated_squared_gradient += gradients * gradients
        steps = self.initial_step / np.sqrt(
            self.stabilizer + self.accumulated_squared_gradient
        )
        local = self.action - steps * gradients
        self.action = self.effective_matrix @ local
