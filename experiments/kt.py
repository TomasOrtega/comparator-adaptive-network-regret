"""Numerically stable scalar Krichevsky--Trofimov utilities."""

from __future__ import annotations

import math

import numpy as np
from numpy.typing import ArrayLike, NDArray
from scipy.special import gammaln

FloatArray = NDArray[np.float64]


def kt_log_potential(
    index: int, state: ArrayLike, endowment: float = 1.0
) -> FloatArray:
    """Return log F_index(state) for the scalar KT potential.

    Parameters
    ----------
    index:
        Nonnegative potential index.
    state:
        Scalar or array with absolute value strictly below ``index + 1``.
    endowment:
        Positive initial wealth.
    """
    if index < 0:
        raise ValueError("index must be nonnegative")
    if endowment <= 0:
        raise ValueError("endowment must be positive")
    s = np.asarray(state, dtype=np.float64)
    if np.any(np.abs(s) >= index + 1 + 1e-12):
        raise ValueError("state is outside the KT potential domain")
    return (
        math.log(endowment)
        + index * math.log(2.0)
        + gammaln((index + 1.0 + s) / 2.0)
        + gammaln((index + 1.0 - s) / 2.0)
        - math.log(math.pi)
        - gammaln(index + 1.0)
    )


def kt_potential(index: int, state: ArrayLike, endowment: float = 1.0) -> FloatArray:
    """Evaluate the scalar KT potential in ordinary floating point."""
    return np.exp(kt_log_potential(index, state, endowment))


def kt_prediction(
    round_index: int, state: ArrayLike, endowment: float = 1.0
) -> FloatArray:
    """Return h_t(state) at online round ``round_index``.

    The computation uses log-gamma functions and is stable throughout the
    horizons used by the reproducibility suite.  The state-domain condition is
    checked explicitly.
    """
    if round_index < 1:
        raise ValueError("round_index must be positive")
    s = np.asarray(state, dtype=np.float64)
    if np.any(np.abs(s) > round_index - 1 + 1e-10):
        raise ValueError("state is outside the reachable KT betting domain")
    out = np.zeros_like(s, dtype=np.float64)
    mask = s != 0.0
    if np.any(mask):
        log_f = kt_log_potential(round_index - 1, s[mask], endowment)
        out[mask] = (s[mask] / round_index) * np.exp(log_f)
    return out


def kt_radial_prediction(
    round_index: int, state: ArrayLike, endowment: float = 1.0
) -> FloatArray:
    """Return the radial Hilbert-space KT prediction.

    ``state`` must have shape ``(..., dimension)``.  The returned array has the
    same shape.  For a nonzero vector ``s`` the prediction is
    ``h_t(||s||) s / ||s||``; the zero vector maps to zero.
    """
    if round_index < 1:
        raise ValueError("round_index must be positive")
    vectors = np.asarray(state, dtype=np.float64)
    if vectors.ndim < 1:
        raise ValueError("radial KT expects at least one vector dimension")
    norms = np.linalg.norm(vectors, axis=-1)
    if np.any(norms > round_index - 1 + 1e-10):
        raise ValueError("state is outside the reachable radial KT domain")
    magnitudes = kt_prediction(round_index, norms, endowment)
    output = np.zeros_like(vectors, dtype=np.float64)
    mask = norms > 0.0
    if np.any(mask):
        output[mask] = (magnitudes[mask] / norms[mask])[..., None] * vectors[mask]
    return output
