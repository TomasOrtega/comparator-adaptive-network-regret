import matplotlib.pyplot as plt
from matplotlib.collections import PathCollection, PolyCollection
import numpy as np
import pandas as pd
import pytest

from experiments.absolute_plotting import (
    plot_absolute_topology,
    select_topology_comparison,
)
from experiments.ieee_plotting import latex_routing_name
from experiments.real_world_plotting import plot_real_world_mae


def test_latex_routing_name_preserves_complete_bipartite_math() -> None:
    assert latex_routing_name("$K_{4,4}$ mass-optimal") == (r"$K_{4,4}$ mass-optimal")


def test_latex_routing_name_escapes_plain_text() -> None:
    assert latex_routing_name("route_with_underscores") == (r"route\_with\_underscores")


def test_absolute_topology_legend_renders_complete_bipartite_math() -> None:
    summary = pd.DataFrame(
        {
            "routing": ["$K_{4,4}$ path-induced"],
            "round": [10],
            "mean_average_regret": [0.1],
            "standard_error": [0.01],
        }
    )

    figure = plot_absolute_topology(summary)
    labels = figure.axes[0].get_legend_handles_labels()[1]
    plt.close(figure)

    assert labels == [r"$K_{4,4}$ path-induced"]


def test_absolute_topology_uses_distinct_line_markers() -> None:
    summary = pd.DataFrame(
        {
            "routing": ["Path tree", "Path tree", "Star tree", "Star tree"],
            "round": [10, 20, 10, 20],
            "mean_average_regret": [0.2, 0.1, 0.3, 0.15],
            "standard_error": [0.01, 0.01, 0.02, 0.02],
        }
    )

    figure = plot_absolute_topology(summary)
    markers = [line.get_marker() for line in figure.axes[0].lines]
    plt.close(figure)

    assert markers == ["o", "s"]


def test_topology_comparison_uses_one_complete_bipartite_certificate() -> None:
    summary = pd.DataFrame(
        {
            "routing": [
                "Complete, optimal",
                "Path tree",
                "Star tree",
                "$K_{4,4}$ path-induced",
                "$K_{4,4}$ mass-optimal",
                "$K_{4,4}$ unit weights",
            ],
            "algorithm": ["Edge-corrected KT"] * 6,
        }
    )

    selected = select_topology_comparison(summary)

    assert selected["routing"].tolist() == [
        "Complete, optimal",
        "Path tree",
        "Star tree",
        "$K_{4,4}$ mass-optimal",
    ]


@pytest.mark.parametrize(("fixed_mean", "display_floor"), [(0.5, 0.285), (2.0, 0.76)])
@pytest.mark.parametrize("large_mae", [100.0, 1e12])
def test_real_world_sweep_limits_axis_and_preserves_observations_and_ribbons(
    fixed_mean: float, display_floor: float, large_mae: float
) -> None:
    datasets = ("cadata", "cpusmall", "space_ga", "abalone")
    fixed_methods = (
        "Edge-corrected KT (complete)",
        "Edge-corrected KT (K5,5)",
        "DECO-II/KT (one gossip step)",
        "Independent KT",
        "Centralized KT oracle",
    )
    summary = pd.DataFrame(
        [
            {
                "dataset": dataset,
                "method": method,
                "mean": fixed_mean,
                "standard_error": 0.1,
            }
            for dataset in datasets
            for method in fixed_methods
        ]
    )
    tuning = pd.DataFrame(
        [
            {
                "dataset": dataset,
                "algorithm": algorithm,
                "initial_step": step,
                "mean_mae": mean,
                "standard_error": 0.1,
            }
            for dataset in datasets
            for algorithm, means in (
                ("D-OGD", (1.0, large_mae, 2.0)),
                ("D-AdaGrad", (2.0, 3.0, 4.0)),
            )
            for step, mean in zip((1.0, 10.0, 100.0), means, strict=True)
        ]
    )
    original_summary = summary.copy(deep=True)
    original_tuning = tuning.copy(deep=True)

    figure = plot_real_world_mae(summary, tuning, datasets)

    for axes in figure.axes:
        np.testing.assert_allclose(axes.lines[-2].get_ydata(), [1.0, large_mae, 2.0])
        np.testing.assert_allclose(axes.lines[-1].get_ydata(), [2.0, 3.0, 4.0])
        np.testing.assert_allclose(axes.get_ylim(), [display_floor, 5.0])
        assert not any(
            isinstance(collection, PathCollection) for collection in axes.collections
        )
        ribbons = [
            collection
            for collection in axes.collections
            if isinstance(collection, PolyCollection)
        ]
        assert len(ribbons[-2].get_paths()) == 1
        vertices = ribbons[-2].get_paths()[0].vertices
        np.testing.assert_allclose(
            sorted(vertices[vertices[:, 0] == 10.0, 1]),
            [large_mae - 0.2, large_mae + 0.2],
        )
    plt.close(figure)

    pd.testing.assert_frame_equal(summary, original_summary)
    pd.testing.assert_frame_equal(tuning, original_tuning)
