import numpy as np

from experiments.kt import kt_potential, kt_prediction


def test_kt_one_step_inequality() -> None:
    rng = np.random.default_rng(9)
    for t in range(1, 80):
        for _ in range(30):
            state = rng.uniform(-(t - 1), t - 1) if t > 1 else 0.0
            outcome = rng.uniform(-1.0, 1.0)
            lhs = float(
                kt_potential(t - 1, state)
                - outcome * kt_prediction(t, np.array([state]))[0]
            )
            rhs = float(kt_potential(t, state - outcome))
            assert lhs + 1e-10 * max(1.0, abs(lhs)) >= rhs


def test_reachable_domain() -> None:
    state = 0.0
    for t in range(1, 200):
        prediction = kt_prediction(t, np.array([state]))[0]
        assert np.isfinite(prediction)
        state -= -1.0 if t % 2 else 1.0
        assert abs(state) <= t
