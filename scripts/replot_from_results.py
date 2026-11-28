"""Regenerate publication figures from the checked-in numerical results.

This command does not rerun simulations or download third-party datasets.  It is
useful for typography-only changes and for verifying that the released raw
outputs determine every figure in the paper.
"""

from __future__ import annotations

from pathlib import Path
import shutil
import sys

import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.ieee_plotting import (  # noqa: E402
    SINGLE_COLUMN_FIGSIZE,
    configure_ieee_plots,
    distinct_line_style,
    latex_text,
)
from experiments.absolute_plotting import (  # noqa: E402
    plot_absolute_topology,
    select_topology_comparison,
)
from experiments.real_world_plotting import (  # noqa: E402
    CUMULATIVE_NETWORK_MAE_LABEL,
    plot_real_world_mae,
)

plt.switch_backend("Agg")
configure_ieee_plots()

RAW = ROOT / "results" / "raw"
FIGURES = ROOT / "results" / "figures"
PAPER_FIGURES = ROOT / "paper" / "figures"


def _save_figure(fig: plt.Figure, stem: str) -> None:
    FIGURES.mkdir(parents=True, exist_ok=True)
    PAPER_FIGURES.mkdir(parents=True, exist_ok=True)
    for suffix in ("pdf", "png"):
        path = FIGURES / f"{stem}.{suffix}"
        fig.savefig(path, bbox_inches="tight", pad_inches=0.02, dpi=300)
        shutil.copy2(path, PAPER_FIGURES / path.name)
    plt.close(fig)


def _signed_log(values: np.ndarray) -> np.ndarray:
    return np.sign(values) * np.log10(1.0 + np.abs(values))


def _plot_kink() -> None:
    data = pd.read_csv(RAW / "adaptive_kink_stress.csv")

    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    for line_index, (name, group) in enumerate(data.groupby("algorithm", sort=False)):
        values = group["cumulative_network_regret"].to_numpy()
        ax.plot(
            group["round"],
            _signed_log(values),
            **distinct_line_style(line_index, len(group)),
            label=latex_text(name),
        )
    ax.axhline(0.0, linewidth=0.8, alpha=0.5)
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel(
        r"$\operatorname{sgn}(R_t^{\mathrm{net}})\log_{10}(1+\lvert R_t^{\mathrm{net}}\rvert)$"
    )
    ax.grid(True, alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "kink_cumulative_regret")

    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    for line_index, (name, group) in enumerate(data.groupby("algorithm", sort=False)):
        magnitude = np.maximum(
            np.abs(group["prediction_min"].to_numpy()),
            np.abs(group["prediction_max"].to_numpy()),
        )
        ax.plot(
            group["round"],
            np.maximum(magnitude, 1e-14),
            **distinct_line_style(line_index, len(group)),
            label=latex_text(name),
        )
    ax.set_yscale("log")
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel(r"$\max_n \lvert x_{n,t}\rvert$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "kink_prediction_magnitude")


def _plot_gossip_counterexample() -> None:
    data = pd.read_csv(RAW / "gossip_counterexample.csv")

    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    for line_index, (name, group) in enumerate(data.groupby("algorithm", sort=False)):
        values = group["cumulative_network_regret"].to_numpy()
        ax.plot(
            group["round"],
            _signed_log(values),
            **distinct_line_style(line_index, len(group)),
            label=latex_text(name),
        )
    ax.axhline(0.0, linewidth=0.8, alpha=0.5)
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel(
        r"$\operatorname{sgn}(R_t^{\mathrm{net}})\log_{10}(1+\lvert R_t^{\mathrm{net}}\rvert)$"
    )
    ax.grid(True, alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "gossip_counterexample_regret")

    baseline = data[data["algorithm"] == "DECO-II/KT (one gossip step)"]
    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    ax.plot(
        baseline["round"],
        np.maximum(baseline["state_spread_after_update"], 1e-14),
        **distinct_line_style(0, len(baseline)),
        label=r"State: $\lvert S_{H,t}-S_{L,t}\rvert$",
    )
    ax.plot(
        baseline["round"],
        np.maximum(baseline["prediction_spread"], 1e-14),
        **distinct_line_style(1, len(baseline)),
        label=r"Prediction: $\lvert x_{H,t}-x_{L,t}\rvert$",
    )
    ax.set_yscale("log")
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel("Disagreement magnitude")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "gossip_state_vs_prediction")

    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    ax.plot(
        baseline["round"],
        _signed_log(baseline["cumulative_network_regret"].to_numpy()),
        **distinct_line_style(0, len(baseline)),
        label="Cross-evaluated network regret",
    )
    ax.plot(
        baseline["round"],
        _signed_log(baseline["cumulative_local_regret"].to_numpy()),
        **distinct_line_style(1, len(baseline)),
        label="Average local regret",
    )
    ax.axhline(0.0, linewidth=0.8, alpha=0.5)
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel(r"$\operatorname{sgn}(R_t)\log_{10}(1+\lvert R_t\rvert)$")
    ax.grid(True, alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "gossip_network_vs_local")


def _plot_absolute_suite() -> None:
    summary = pd.read_csv(RAW / "absolute_summary.csv")

    fig = plot_absolute_topology(select_topology_comparison(summary))
    _save_figure(fig, "absolute_topology_average_regret")

    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    path = pd.concat(
        [
            summary[
                (summary["routing"] == "Path tree")
                & (summary["algorithm"] == "Edge-corrected KT")
            ],
            summary[summary["routing"] == "Reference"],
        ],
        ignore_index=True,
    )
    for line_index, (algorithm, group) in enumerate(
        path.groupby("algorithm", sort=False)
    ):
        x = group["round"].to_numpy()
        y = group["mean_average_regret"].to_numpy()
        error = group["standard_error"].to_numpy()
        ax.plot(
            x,
            y,
            **distinct_line_style(line_index, len(x)),
            label=latex_text(algorithm),
        )
        ax.fill_between(x, y - 2.0 * error, y + 2.0 * error, alpha=0.15)
    ax.set_xscale("log")
    ax.set_xlabel(r"Online round $t$")
    ax.set_ylabel(r"Average network regret $R_t^{\mathrm{net}}/t$")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(frameon=False)
    _save_figure(fig, "absolute_method_comparison")


def _plot_real_world() -> None:
    summary = pd.read_csv(RAW / "real_world_plot_summary.csv")
    dataset_order = ["cadata", "cpusmall", "space_ga", "abalone"]
    tuning = pd.read_csv(RAW / "real_world_tuning.csv")
    fig = plot_real_world_mae(
        summary,
        tuning,
        dataset_order,
    )
    _save_figure(fig, "real_world_mae_sweep")

    trajectories = pd.read_csv(RAW / "real_world_trajectories.csv.gz")
    curve_methods = [
        "Edge-corrected KT (complete)",
        "DECO-II/KT (one gossip step)",
        "Independent KT",
        "D-AdaGrad",
        "D-OGD (default)",
        "Centralized KT oracle",
    ]
    curves = trajectories[
        (trajectories["dataset"] == "cadata")
        & (trajectories["method"].isin(curve_methods))
    ]
    fig, ax = plt.subplots(figsize=SINGLE_COLUMN_FIGSIZE)
    for line_index, (method, group) in enumerate(curves.groupby("method", sort=False)):
        aggregate = group.groupby("round", as_index=False).agg(
            mean=("average_network_loss", "mean"),
            standard_error=(
                "average_network_loss",
                lambda values: (
                    float(np.std(values, ddof=1) / np.sqrt(len(values)))
                    if len(values) > 1
                    else 0.0
                ),
            ),
        )
        x_values = aggregate["round"].to_numpy()
        means = aggregate["mean"].to_numpy()
        errors = aggregate["standard_error"].to_numpy()
        ax.plot(
            x_values,
            means,
            **distinct_line_style(line_index, len(x_values)),
            label=latex_text(method),
        )
        ax.fill_between(
            x_values, means - 2.0 * errors, means + 2.0 * errors, alpha=0.12
        )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel(r"Online round $t$ (\texttt{cadata}; log scale)")
    ax.set_ylabel(CUMULATIVE_NETWORK_MAE_LABEL)
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(frameon=False, fontsize=6.0)
    _save_figure(fig, "real_world_cadata_trajectory")


def main() -> None:
    _plot_kink()
    _plot_gossip_counterexample()
    _plot_absolute_suite()
    _plot_real_world()
    print("Publication figures regenerated from results/raw.")


if __name__ == "__main__":
    main()
