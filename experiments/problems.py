"""Synthetic online convex optimization problems."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from numpy.typing import NDArray

FloatArray = NDArray[np.float64]


@dataclass(frozen=True)
class KinkRound:
    high_node: int
    low_node: int
    low_kink: float
    high_slope: float = -17.0 / 18.0
    low_left_slope: float = -1.0 / 18.0
    low_right_slope: float = 1.0
    kink_active: bool = True

    def subgradients(self) -> FloatArray:
        gradients = np.empty(2, dtype=np.float64)
        gradients[self.high_node] = self.high_slope
        gradients[self.low_node] = self.low_left_slope
        return gradients

    def subgradients_at(self, predictions: FloatArray) -> FloatArray:
        values = np.asarray(predictions, dtype=np.float64)
        if values.shape != (2,):
            raise ValueError("the counterexample has exactly two nodes")
        gradients = self.subgradients()
        if self.kink_active and values[self.low_node] > self.low_kink:
            gradients[self.low_node] = self.low_right_slope
        return gradients

    def local_losses(self, points: FloatArray) -> FloatArray:
        """Return a 2 x len(points) array of local loss values."""
        points = np.asarray(points, dtype=np.float64)
        values = np.empty((2, len(points)), dtype=np.float64)
        values[self.high_node] = self.high_slope * points
        left = self.low_left_slope * points
        if not self.kink_active:
            values[self.low_node] = left
            return values
        right = self.low_left_slope * self.low_kink + self.low_right_slope * (
            points - self.low_kink
        )
        values[self.low_node] = np.where(points <= self.low_kink, left, right)
        return values


def make_kink_round(predictions: FloatArray, *, kink_active: bool = True) -> KinkRound:
    if predictions.shape != (2,):
        raise ValueError("the kink stress test has exactly two nodes")
    high = int(np.argmax(predictions))
    low = 1 - high
    return KinkRound(
        high_node=high,
        low_node=low,
        low_kink=float(predictions[low]),
        kink_active=kink_active,
    )


def heterogeneous_absolute_data(
    number_of_nodes: int,
    horizon: int,
    seed: int,
) -> FloatArray:
    """Generate heterogeneous scalar targets for absolute losses."""
    if number_of_nodes < 2 or horizon < 1:
        raise ValueError("invalid dimensions")
    rng = np.random.default_rng(seed)
    local_centers = 1.0 + 1.5 * np.linspace(-1.0, 1.0, number_of_nodes)
    time = np.arange(horizon, dtype=np.float64)
    common_drift = 0.25 * np.sin(2.0 * np.pi * time / 250.0)
    noise = 0.30 * rng.standard_normal((number_of_nodes, horizon))
    return local_centers[:, None] + common_drift[None, :] + noise


@dataclass(frozen=True, init=False)
class FixedGossipKinkRound(KinkRound):
    """One round of the precomputed two-node gossip counterexample."""

    def __init__(
        self,
        low_kink: float,
        kink_active: bool,
        high_node: int = 0,
        low_node: int = 1,
        high_slope: float = -17.0 / 18.0,
        low_left_slope: float = -1.0 / 18.0,
        low_right_slope: float = 1.0,
    ) -> None:
        super().__init__(
            high_node,
            low_node,
            low_kink,
            high_slope,
            low_left_slope,
            low_right_slope,
            kink_active,
        )


def precompute_gossip_kink_sequence(
    horizon: int,
    mixing_matrix: FloatArray,
    gossip_steps: int = 1,
    endowment: float = 1.0,
) -> tuple[list[FixedGossipKinkRound], FloatArray, FloatArray]:
    """Precompute the oblivious loss sequence used by the gossip theorem.

    The sequence is generated from the trajectory that receives the fixed valid
    subgradients ``(-17/18, -1/18)`` and then applies the requested gossip
    steps.  Once generated, the resulting piecewise-linear losses are fixed and
    can be presented to every algorithm in exactly the same order.
    """
    from .kt import kt_prediction

    if horizon < 1 or gossip_steps < 1:
        raise ValueError("invalid counterexample parameters")
    matrix = np.asarray(mixing_matrix, dtype=np.float64)
    if matrix.shape != (2, 2):
        raise ValueError("the gossip counterexample requires a 2 x 2 matrix")
    effective = np.linalg.matrix_power(matrix, gossip_steps)
    state = np.zeros(2, dtype=np.float64)
    prescribed = np.array([-17.0 / 18.0, -1.0 / 18.0], dtype=np.float64)
    states_before = np.empty((horizon, 2), dtype=np.float64)
    baseline_predictions = np.empty((horizon, 2), dtype=np.float64)
    rounds: list[FixedGossipKinkRound] = []
    for offset in range(horizon):
        round_index = offset + 1
        states_before[offset] = state
        prediction = kt_prediction(round_index, state, endowment)
        baseline_predictions[offset] = prediction
        kink_active = bool(prediction[1] > 0.0 and prediction[0] > prediction[1])
        rounds.append(
            FixedGossipKinkRound(
                low_kink=float(prediction[1]),
                kink_active=kink_active,
            )
        )
        state = effective @ (state - prescribed)
    return rounds, states_before, baseline_predictions
