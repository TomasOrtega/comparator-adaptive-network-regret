"""Black-box bounded-feedback online linear learners.

The edge-correction wrapper in :mod:`experiments.algorithms` depends only on
these small predict/update interfaces.  KT is one concrete implementation; the
graph correction does not inspect or share the learner's internal state.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol, runtime_checkable

import numpy as np
from numpy.typing import ArrayLike, NDArray

from .kt import kt_prediction

FloatArray = NDArray[np.float64]


@runtime_checkable
class ScalarOnlineLinearLearner(Protocol):
    """Causal scalar learner for outcomes in ``[-1, 1]``."""

    def predict(self) -> float:
        """Return the next unscaled online-linear action."""

    def update(self, feedback: float) -> None:
        """Consume the bounded scalar feedback for the current round."""


@runtime_checkable
class VectorOnlineLinearLearner(Protocol):
    """Causal Euclidean learner for feedback in the unit ball."""

    dimension: int

    def predict(self) -> FloatArray:
        """Return the next unscaled vector action."""

    def update(self, feedback: ArrayLike) -> None:
        """Consume unit-ball feedback for the current round."""


@dataclass
class ScalarKTLearner:
    """Scalar KT, wealth-based by default.

    Set ``potential_based=True`` to use potential-based KT.
    """

    endowment: float = 1.0
    potential_based: bool = False

    def __post_init__(self) -> None:
        if not np.isfinite(self.endowment) or self.endowment <= 0:
            raise ValueError("endowment must be positive and finite")
        self.state = 0.0
        self.wealth = float(self.endowment)
        self.round_index = 0
        self.last_prediction = 0.0

    def predict(self) -> float:
        self.round_index += 1
        if self.potential_based:
            self.last_prediction = float(
                kt_prediction(self.round_index, self.state, self.endowment)
            )
        else:
            self.last_prediction = self.state / self.round_index * self.wealth
        return self.last_prediction

    def update(self, feedback: float) -> None:
        value = float(feedback)
        if not np.isfinite(value) or abs(value) > 1.0 + 1e-10:
            raise ValueError("scalar feedback must lie in [-1, 1]")
        self.wealth -= value * self.last_prediction
        self.state -= value


@dataclass
class RadialKTLearner:
    """Wealth-based radial KT with vector state and scalar wealth."""

    dimension: int
    endowment: float = 1.0

    def __post_init__(self) -> None:
        if self.dimension < 1:
            raise ValueError("dimension must be positive")
        if not np.isfinite(self.endowment) or self.endowment <= 0:
            raise ValueError("endowment must be positive and finite")
        self.state = np.zeros(self.dimension, dtype=np.float64)
        self.wealth = float(self.endowment)
        self.round_index = 0
        self.last_prediction = np.zeros(self.dimension, dtype=np.float64)

    def predict(self) -> FloatArray:
        self.round_index += 1
        self.last_prediction = self.state / self.round_index * self.wealth
        return self.last_prediction.copy()

    def update(self, feedback: ArrayLike) -> None:
        value = np.asarray(feedback, dtype=np.float64)
        if value.shape != (self.dimension,):
            raise ValueError("vector feedback shape mismatch")
        if not np.all(np.isfinite(value)):
            raise ValueError("vector feedback must be finite")
        if np.linalg.norm(value) > 1.0 + 1e-9:
            raise ValueError("vector feedback must lie in the unit ball")
        self.wealth -= float(np.dot(value, self.last_prediction))
        self.state -= value
