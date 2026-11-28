"""Shared plotting helpers for the real-world experiment."""

from __future__ import annotations

from collections.abc import Iterable

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np
import pandas as pd

from .ieee_plotting import (
    LINE_MARKERS,
    WIDE_GRID_FIGSIZE,
    distinct_line_style,
    latex_text,
)

_FIXED_METHODS = (
    "Edge-corrected KT (complete)",
    "Edge-corrected KT (K5,5)",
    "DECO-II/KT (one gossip step)",
    "Independent KT",
    "Centralized KT oracle",
)
_STEP_METHODS = ("D-OGD", "D-AdaGrad")
_METHOD_ORDER = (*_STEP_METHODS, *_FIXED_METHODS)
_METHOD_INDEX = {method: index for index, method in enumerate(_METHOD_ORDER)}
_MAX_SWEEP_MULTIPLE = 5.0
_METHOD_STYLES = {
    "D-OGD": ("C0", "-", 1.35),
    "D-AdaGrad": ("C1", "-", 1.35),
    "Edge-corrected KT (complete)": ("C2", "--", 0.95),
    "Edge-corrected KT (K5,5)": ("C3", "-.", 0.95),
    "DECO-II/KT (one gossip step)": ("C4", ":", 1.05),
    "Independent KT": ("C5", "--", 0.95),
    "Centralized KT oracle": ("C6", "-.", 0.95),
}
TERMINAL_NETWORK_MAE_LABEL = "Average network loss"
CUMULATIVE_NETWORK_MAE_LABEL = "Average network loss"


def _method_label(method: str) -> str:
    if method == "Edge-corrected KT (K5,5)":
        return r"Edge-corrected KT ($K_{5,5}$)"
    return latex_text(method)


def _summary_row(summary: pd.DataFrame, dataset: str, method: str) -> pd.Series:
    rows = summary[(summary["dataset"] == dataset) & (summary["method"] == method)]
    if len(rows) != 1:
        raise ValueError(f"expected one summary row for {dataset}/{method}")
    return rows.iloc[0]


def plot_real_world_mae(
    summary: pd.DataFrame,
    tuning: pd.DataFrame,
    dataset_order: Iterable[str],
) -> plt.Figure:
    """Plot average network loss against initial stepsize in one panel per dataset."""
    datasets = tuple(dataset_order)
    if len(datasets) != 4:
        raise ValueError("the publication plot requires four datasets")
    required = {
        "dataset",
        "algorithm",
        "initial_step",
        "mean_mae",
        "standard_error",
    }
    missing = required.difference(tuning.columns)
    if missing:
        raise ValueError(f"tuning data is missing columns: {sorted(missing)}")

    step_values = tuning["initial_step"].to_numpy(dtype=np.float64)
    if step_values.size == 0 or np.any(step_values <= 0):
        raise ValueError("tuning data must contain positive initial steps")
    step_limits = (float(np.min(step_values)), float(np.max(step_values)))
    reference_steps = np.geomspace(*step_limits, 5)

    fig, axes = plt.subplots(2, 2, figsize=WIDE_GRID_FIGSIZE, sharex=True, sharey=False)
    for dataset, ax in zip(datasets, axes.flat, strict=True):
        dataset_tuning = tuning[tuning["dataset"] == dataset]
        sweep_minimum = float(dataset_tuning["mean_mae"].min())
        if not np.isfinite(sweep_minimum) or sweep_minimum <= 0.0:
            raise ValueError(f"invalid tuning minimum for {dataset}")
        display_ceiling = _MAX_SWEEP_MULTIPLE * sweep_minimum
        lower_bounds = [sweep_minimum]

        for method in _FIXED_METHODS:
            row = _summary_row(summary, dataset, method)
            mean = float(row["mean"])
            radius = 2.0 * float(row["standard_error"])
            lower_bounds.extend((mean, mean - radius))
            color, linestyle, linewidth = _METHOD_STYLES[method]
            means = np.full_like(reference_steps, mean)
            radii = np.full_like(reference_steps, radius)
            ax.plot(
                reference_steps,
                means,
                color=color,
                linewidth=linewidth,
                zorder=2,
                **distinct_line_style(
                    _METHOD_INDEX[method],
                    len(reference_steps),
                    linestyle=linestyle,
                ),
            )
            ax.fill_between(
                reference_steps,
                np.maximum(0.0, means - radii),
                means + radii,
                color=color,
                alpha=0.16,
                linewidth=0.0,
                zorder=1,
            )

        for method in _STEP_METHODS:
            curve = tuning[
                (tuning["dataset"] == dataset) & (tuning["algorithm"] == method)
            ].sort_values("initial_step")
            if curve.empty:
                raise ValueError(f"missing tuning curve for {dataset}/{method}")
            steps = curve["initial_step"].to_numpy(dtype=np.float64)
            means = curve["mean_mae"].to_numpy(dtype=np.float64)
            radii = 2.0 * curve["standard_error"].to_numpy(dtype=np.float64)
            lower_bounds.extend(means - radii)
            color, linestyle, linewidth = _METHOD_STYLES[method]
            ax.plot(
                steps,
                means,
                color=color,
                linewidth=linewidth,
                zorder=4,
                **distinct_line_style(
                    _METHOD_INDEX[method],
                    len(steps),
                    linestyle=linestyle,
                ),
            )
            ax.fill_between(
                steps,
                np.maximum(0.0, means - radii),
                means + radii,
                color=color,
                alpha=0.22,
                linewidth=0.0,
                zorder=3,
            )

        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(step_limits)
        display_floor = 0.95 * min(value for value in lower_bounds if value > 0.0)
        ax.set_ylim(bottom=display_floor, top=display_ceiling)
        ax.set_title(latex_text(dataset))
        ax.grid(True, which="both", alpha=0.25)

    legend_handles = []
    for method in _METHOD_ORDER:
        color, linestyle, linewidth = _METHOD_STYLES[method]
        legend_handles.append(
            Line2D(
                [],
                [],
                color=color,
                linestyle=linestyle,
                linewidth=linewidth,
                marker=LINE_MARKERS[_METHOD_INDEX[method]],
                markersize=3.0,
                markerfacecolor="white",
                markeredgewidth=0.6,
                label=_method_label(method),
            )
        )
    fig.legend(
        handles=legend_handles,
        loc="upper center",
        bbox_to_anchor=(0.5, 0.995),
        ncol=4,
        fontsize=6.0,
        frameon=False,
    )
    fig.supxlabel(r"Initial stepsize $\eta_0$ (D--OGD and D--AdaGrad)", y=0.02)
    fig.supylabel(TERMINAL_NETWORK_MAE_LABEL, x=0.02)
    fig.subplots_adjust(
        left=0.1,
        right=0.995,
        bottom=0.13,
        top=0.87,
        wspace=0.18,
        hspace=0.24,
    )
    return fig
