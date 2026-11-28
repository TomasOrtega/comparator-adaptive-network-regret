"""Plotting helpers for the heterogeneous absolute-loss suite."""

from __future__ import annotations

import matplotlib.pyplot as plt
import pandas as pd

from .ieee_plotting import (
    SINGLE_COLUMN_FIGSIZE,
    distinct_line_style,
    latex_routing_name,
)

_TOPOLOGY_COMPARISON_ROUTES = {
    "Complete, optimal",
    "Path tree",
    "Star tree",
    "$K_{4,4}$ mass-optimal",
}


def select_topology_comparison(summary: pd.DataFrame) -> pd.DataFrame:
    """Select the corrected certificates used in the topology figure."""
    return summary[
        (summary["algorithm"] == "Edge-corrected KT")
        & summary["routing"].isin(_TOPOLOGY_COMPARISON_ROUTES)
    ]


def plot_absolute_topology(summary: pd.DataFrame) -> plt.Figure:
    """Plot the corrected-method topology comparison."""

    figure, axes = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    for line_index, (routing_name, group) in enumerate(
        summary.groupby("routing", sort=False)
    ):
        rounds = group["round"].to_numpy()
        regret = group["mean_average_regret"].to_numpy()
        error = group["standard_error"].to_numpy()
        axes.plot(
            rounds,
            regret,
            **distinct_line_style(line_index, len(rounds)),
            label=latex_routing_name(routing_name),
        )
        axes.fill_between(
            rounds,
            regret - 2.0 * error,
            regret + 2.0 * error,
            alpha=0.15,
        )
    axes.set_xscale("log")
    axes.set_xlabel(r"Online round $t$")
    axes.set_ylabel(r"Average network regret $R_t^{\mathrm{net}}/t$")
    axes.grid(True, which="both", alpha=0.25)
    axes.legend(frameon=False, ncol=2, fontsize=6.0)
    return figure
