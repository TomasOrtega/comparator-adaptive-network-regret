"""Real-world decentralized online regression experiments."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Iterable, Mapping

import networkx as nx
import numpy as np
import pandas as pd
from numpy.typing import NDArray

from .algorithms import (
    DecentralizedAdaGrad,
    DecentralizedOGD,
    VectorCentralizedKT,
    VectorEdgeCorrectedKT,
    VectorGossipKT,
    VectorIndependentKT,
)
from .real_data import PreparedDataset, shuffled_batches
from .routing import (
    RoutingData,
    average_pairwise_norm,
    certificate_from_weights,
    exact_cut_dominating_certificate,
    metropolis_matrix,
    optimal_complete_weights,
)

FloatArray = NDArray[np.float64]

DEFAULT_KT_ENDOWMENT = 1.0
DEFAULT_INITIAL_STEPS = tuple(float(value) for value in np.geomspace(1e-3, 1e7, 51))
_STEP_SWEEP_ALGORITHMS = {
    "D-OGD sweep": "D-OGD",
    "D-AdaGrad sweep": "D-AdaGrad",
}


def _cut_optimal_complete_bipartite_certificate(
    left_size: int, right_size: int
) -> RoutingData:
    """Average the max-load optimum over complete-bipartite edge symmetries."""
    graph = nx.complete_bipartite_graph(left_size, right_size)
    optimum = exact_cut_dominating_certificate(graph)
    edge_weight = optimum.total_weight / graph.number_of_edges()
    return certificate_from_weights(
        graph,
        {edge: edge_weight for edge in graph.edges()},
        construction=optimum.construction,
        validate_cuts=True,
    )


@dataclass(frozen=True)
class MethodSpec:
    name: str
    family: str
    communication: str
    directed_vector_messages: int | None
    factory: Callable[[], object]
    hindsight_selected: bool = False
    initial_step: float | None = None


@dataclass(frozen=True)
class RealWorldResult:
    trajectories: pd.DataFrame
    terminal: pd.DataFrame
    tuning: pd.DataFrame
    metadata: pd.DataFrame

    def save(self, raw_directory: Path) -> None:
        raw_directory.mkdir(parents=True, exist_ok=True)
        self.trajectories.to_csv(
            raw_directory / "real_world_trajectories.csv.gz",
            index=False,
            float_format="%.10g",
            compression={"method": "gzip", "compresslevel": 1, "mtime": 1},
        )
        self.terminal.to_csv(raw_directory / "real_world_terminal.csv", index=False)
        self.tuning.to_csv(raw_directory / "real_world_tuning.csv", index=False)
        self.metadata.to_csv(raw_directory / "real_world_metadata.csv", index=False)


def _absolute_regression_quantities(
    actions: FloatArray,
    local_features: FloatArray,
    local_labels: FloatArray,
    comparator: FloatArray,
) -> tuple[float, float, FloatArray]:
    """Return cross-evaluated loss, comparator loss, and local subgradients."""
    if actions.ndim != 2 or local_features.shape != actions.shape:
        raise ValueError("actions and local features must have the same matrix shape")
    local_predictions = np.sum(actions * local_features, axis=1)
    residual = local_predictions - local_labels
    gradients = np.sign(residual)[:, None] * local_features
    cross_predictions = actions @ local_features.T
    network_loss = float(np.mean(np.abs(cross_predictions - local_labels[None, :])))
    comparator_loss = float(np.mean(np.abs(local_features @ comparator - local_labels)))
    return network_loss, comparator_loss, gradients


def _method_specs(
    number_of_nodes: int,
    dimension: int,
    bipartite_certificate: RoutingData,
    bipartite_name: str,
    complete_routing: RoutingData,
    bipartite_matrix: FloatArray,
    ogd_steps: Iterable[float],
    adagrad_steps: Iterable[float],
    include_complete: bool,
    kt_endowment: float,
) -> list[MethodSpec]:
    bipartite_messages = bipartite_certificate.directed_words_per_round
    complete_messages = complete_routing.directed_words_per_round
    specs = [
        MethodSpec(
            name=f"Edge-corrected KT ({bipartite_name})",
            family="Edge-corrected KT",
            communication=f"one prediction exchange on {bipartite_name} edges",
            directed_vector_messages=bipartite_messages,
            factory=lambda: VectorEdgeCorrectedKT(
                bipartite_certificate, dimension, kt_endowment
            ),
        ),
        MethodSpec(
            name="DECO-II/KT (one gossip step)",
            family="DECO-II/KT",
            communication=f"one state-averaging exchange on {bipartite_name} edges",
            directed_vector_messages=bipartite_messages,
            factory=lambda: VectorGossipKT(
                bipartite_matrix, dimension, gossip_steps=1, endowment=kt_endowment
            ),
        ),
        MethodSpec(
            name="Independent KT",
            family="Independent KT",
            communication="none",
            directed_vector_messages=0,
            factory=lambda: VectorIndependentKT(
                number_of_nodes, dimension, kt_endowment
            ),
        ),
        MethodSpec(
            name="D-OGD (default)",
            family="D-OGD",
            communication=f"one action-averaging exchange on {bipartite_name} edges",
            directed_vector_messages=bipartite_messages,
            factory=lambda: DecentralizedOGD(
                bipartite_matrix, dimension, initial_step=1.0
            ),
            initial_step=1.0,
        ),
        MethodSpec(
            name="D-AdaGrad",
            family="D-AdaGrad",
            communication=f"one action-averaging exchange on {bipartite_name} edges",
            directed_vector_messages=bipartite_messages,
            factory=lambda: DecentralizedAdaGrad(
                bipartite_matrix, dimension, initial_step=1.0
            ),
            initial_step=1.0,
        ),
        MethodSpec(
            name="Centralized KT oracle",
            family="Centralized KT",
            communication="central all-reduce and broadcast",
            directed_vector_messages=None,
            factory=lambda: VectorCentralizedKT(
                number_of_nodes, dimension, kt_endowment
            ),
        ),
    ]
    if include_complete:
        specs.insert(
            1,
            MethodSpec(
                name="Edge-corrected KT (complete)",
                family="Edge-corrected KT",
                communication="one prediction exchange on all pairs",
                directed_vector_messages=complete_messages,
                factory=lambda: VectorEdgeCorrectedKT(
                    complete_routing, dimension, kt_endowment
                ),
            ),
        )
    for step in ogd_steps:
        specs.append(
            MethodSpec(
                name=f"D-OGD (eta={step:g})",
                family="D-OGD sweep",
                communication=f"one action-averaging exchange on {bipartite_name} edges",
                directed_vector_messages=bipartite_messages,
                factory=lambda step=step: DecentralizedOGD(
                    bipartite_matrix, dimension, initial_step=step
                ),
                initial_step=step,
            )
        )
    for step in adagrad_steps:
        specs.append(
            MethodSpec(
                name=f"D-AdaGrad (eta={step:.6g})",
                family="D-AdaGrad sweep",
                communication=f"one action-averaging exchange on {bipartite_name} edges",
                directed_vector_messages=bipartite_messages,
                factory=lambda step=step: DecentralizedAdaGrad(
                    bipartite_matrix, dimension, initial_step=step
                ),
                initial_step=step,
            )
        )
    return specs


def _run_one_method(
    spec: MethodSpec,
    dataset: PreparedDataset,
    feature_batches: FloatArray,
    label_batches: FloatArray,
    seed: int,
    *,
    terminal_only: bool = False,
) -> list[dict[str, object]]:
    learner = spec.factory()
    cumulative_regret = 0.0
    cumulative_loss = 0.0
    cumulative_comparator = 0.0
    records: list[dict[str, object]] = []
    for offset, (features, labels) in enumerate(
        zip(feature_batches, label_batches, strict=True), start=1
    ):
        actions = np.asarray(learner.predict(), dtype=np.float64)
        network_loss, comparator_loss, gradients = _absolute_regression_quantities(
            actions, features, labels, dataset.comparator
        )
        regret = network_loss - comparator_loss
        cumulative_regret += regret
        cumulative_loss += network_loss
        cumulative_comparator += comparator_loss
        learner.update(gradients)
        if terminal_only and offset < len(feature_batches):
            continue
        auxiliary = np.nan
        certificate_gap = np.nan
        if isinstance(learner, VectorEdgeCorrectedKT):
            auxiliary = learner.auxiliary_linear_loss(dataset.comparator)
            certificate_gap = auxiliary - regret
        records.append(
            {
                "dataset": dataset.name,
                "seed": seed,
                "method": spec.name,
                "family": spec.family,
                "round": offset,
                "network_loss": network_loss,
                "comparator_loss": comparator_loss,
                "network_regret": regret,
                "cumulative_network_loss": cumulative_loss,
                "cumulative_comparator_loss": cumulative_comparator,
                "cumulative_network_regret": cumulative_regret,
                "average_network_loss": cumulative_loss / offset,
                "average_network_regret": cumulative_regret / offset,
                "relative_network_mae": (
                    cumulative_loss / offset / dataset.baseline_mae
                ),
                "model_disagreement": average_pairwise_norm(actions),
                "maximum_model_norm": float(np.max(np.linalg.norm(actions, axis=1))),
                "auxiliary_linear_loss": auxiliary,
                "certificate_gap": certificate_gap,
                "directed_vector_messages_per_round": (
                    np.nan
                    if spec.directed_vector_messages is None
                    else spec.directed_vector_messages
                ),
                "hindsight_selected": spec.hindsight_selected,
                "initial_step": spec.initial_step,
            }
        )
    return records


def _summarize_step_sweeps(
    terminal: pd.DataFrame,
) -> tuple[pd.DataFrame, pd.DataFrame]:
    if terminal.empty:
        columns = [
            "dataset",
            "algorithm",
            "method",
            "initial_step",
            "mean_mae",
            "standard_error",
        ]
        return pd.DataFrame(columns=columns), pd.DataFrame(
            columns=["dataset", "initial_step"]
        )
    tuning = terminal.groupby(
        ["dataset", "family", "method", "initial_step"], as_index=False
    ).agg(
        mean_mae=("average_network_loss", "mean"),
        standard_error=(
            "average_network_loss",
            lambda values: (
                float(np.std(values, ddof=1) / np.sqrt(len(values)))
                if len(values) > 1
                else 0.0
            ),
        ),
    )
    tuning["algorithm"] = tuning["family"].map(_STEP_SWEEP_ALGORITHMS)
    tuning = tuning[
        [
            "dataset",
            "algorithm",
            "method",
            "initial_step",
            "mean_mae",
            "standard_error",
        ]
    ].sort_values(["dataset", "algorithm", "initial_step"])
    ogd_tuning = tuning[tuning["algorithm"] == "D-OGD"].sort_values(
        ["dataset", "mean_mae", "initial_step"]
    )
    selected = ogd_tuning.groupby("dataset", as_index=False).first()[
        ["dataset", "initial_step"]
    ]
    return tuning, selected


def run_real_world_suite(
    datasets: Mapping[str, PreparedDataset],
    *,
    number_of_nodes: int = 10,
    seeds: Iterable[int] = range(5),
    maximum_rounds: int | None = None,
    include_complete: bool = True,
    ogd_steps: Iterable[float] = DEFAULT_INITIAL_STEPS,
    adagrad_steps: Iterable[float] | None = None,
    kt_endowment: float = DEFAULT_KT_ENDOWMENT,
) -> RealWorldResult:
    """Run all real-world methods and return tidy reproducibility tables."""
    if number_of_nodes < 2:
        raise ValueError("at least two nodes are required")
    seed_values = tuple(seeds)
    if not seed_values:
        raise ValueError("at least one seed is required")
    ogd_step_values = tuple(float(step) for step in ogd_steps)
    adagrad_step_values = (
        ogd_step_values
        if adagrad_steps is None
        else tuple(float(step) for step in adagrad_steps)
    )
    if not ogd_step_values or not adagrad_step_values:
        raise ValueError("each initial-step sweep must contain at least one value")
    if not all(
        np.isfinite(step) and step > 0
        for step in (*ogd_step_values, *adagrad_step_values)
    ):
        raise ValueError("initial steps must be positive and finite")
    left_partition = number_of_nodes // 2
    right_partition = number_of_nodes - left_partition
    bipartite_name = f"K{left_partition},{right_partition}"
    bipartite_certificate = _cut_optimal_complete_bipartite_certificate(
        left_partition, right_partition
    )
    complete_routing = optimal_complete_weights(number_of_nodes)
    bipartite_matrix = metropolis_matrix(bipartite_certificate.graph)
    records: list[dict[str, object]] = []
    sweep_terminal_records: list[dict[str, object]] = []
    metadata: list[dict[str, object]] = []
    for dataset_name, dataset in datasets.items():
        specs = _method_specs(
            number_of_nodes,
            dataset.dimension,
            bipartite_certificate,
            bipartite_name,
            complete_routing,
            bipartite_matrix,
            ogd_step_values,
            adagrad_step_values,
            include_complete,
            kt_endowment,
        )
        for seed in seed_values:
            features, labels = shuffled_batches(
                dataset,
                number_of_nodes,
                seed,
                maximum_rounds=maximum_rounds,
            )
            for spec in specs:
                is_sweep = spec.family in _STEP_SWEEP_ALGORITHMS
                method_records = _run_one_method(
                    spec,
                    dataset,
                    features,
                    labels,
                    seed,
                    terminal_only=is_sweep,
                )
                if is_sweep:
                    sweep_terminal_records.extend(method_records)
                else:
                    records.extend(method_records)
        metadata.append(
            {
                "dataset": dataset_name,
                "examples": dataset.rows,
                "dimension_with_intercept": dataset.dimension,
                "rounds_per_seed": min(
                    dataset.rows // number_of_nodes,
                    maximum_rounds
                    if maximum_rounds is not None
                    else dataset.rows // number_of_nodes,
                ),
                "median_baseline_mae": dataset.baseline_mae,
                "offline_lad_mae": dataset.comparator_mae,
                "bipartite_topology": bipartite_name,
                "bipartite_construction": bipartite_certificate.construction,
                "bipartite_scale": bipartite_certificate.scale,
                "complete_scale": complete_routing.scale,
                "bipartite_vector_messages": (
                    bipartite_certificate.directed_words_per_round
                ),
                "complete_vector_messages": complete_routing.directed_words_per_round,
            }
        )
    tuning, selected_steps = _summarize_step_sweeps(
        pd.DataFrame.from_records(sweep_terminal_records)
    )
    for dataset_name, initial_step in selected_steps.itertuples(index=False):
        dataset = datasets[dataset_name]
        dimension = dataset.dimension
        hindsight_spec = MethodSpec(
            name="D-OGD (hindsight selected)",
            family="D-OGD hindsight",
            communication=f"one action-averaging exchange on {bipartite_name} edges",
            directed_vector_messages=bipartite_certificate.directed_words_per_round,
            factory=lambda step=initial_step, dimension=dimension: DecentralizedOGD(
                bipartite_matrix, dimension, initial_step=step
            ),
            hindsight_selected=True,
            initial_step=initial_step,
        )
        for seed in seed_values:
            features, labels = shuffled_batches(
                dataset,
                number_of_nodes,
                seed,
                maximum_rounds=maximum_rounds,
            )
            records.extend(
                _run_one_method(hindsight_spec, dataset, features, labels, seed)
            )
    all_trajectories = pd.DataFrame.from_records(records)
    terminal = (
        all_trajectories.sort_values("round")
        .groupby(["dataset", "seed", "method", "family"], as_index=False)
        .tail(1)
        .reset_index(drop=True)
    )
    return RealWorldResult(
        trajectories=all_trajectories,
        terminal=terminal,
        tuning=tuning,
        metadata=pd.DataFrame.from_records(metadata),
    )
