"""Weighted graph-total-variation certificates and corrections."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from itertools import combinations

import networkx as nx
import numpy as np
from numpy.typing import ArrayLike, NDArray
from scipy.optimize import linprog

Edge = tuple[int, int]
FloatArray = NDArray[np.float64]


def canonical_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def _validated_nodes(graph: nx.Graph) -> list[int]:
    if not nx.is_connected(graph):
        raise ValueError("the correction graph must be connected")
    nodes = sorted(graph.nodes())
    if nodes != list(range(len(nodes))):
        raise ValueError("nodes must be labeled 0, ..., N-1")
    if len(nodes) < 2:
        raise ValueError("at least two nodes are required")
    return nodes


@dataclass(frozen=True)
class TVCertificate:
    """Cut-dominating weighted graph-total-variation certificate."""

    graph: nx.Graph
    weights: Mapping[Edge, float]
    local_loads: Mapping[int, float]
    scale: float
    construction: str = "custom"

    @property
    def loads(self) -> Mapping[Edge, float]:
        """Backward-compatible alias for route-induced edge loads."""
        return self.weights

    @property
    def directed_words_per_round(self) -> int:
        return 2 * self.graph.number_of_edges()

    @property
    def total_weight(self) -> float:
        """Return ``sum_e beta_e``."""
        return float(sum(self.weights.values()))

    @property
    def average_scale(self) -> float:
        """Dimensionless average local scale ``1 + 2 sum_e beta_e``."""
        return 1.0 + 2.0 * self.total_weight

    def node_scales(self, gradient_bound: float = 1.0) -> FloatArray:
        """Return ``G (1 + kappa_n)`` in node-label order."""
        bound = float(gradient_bound)
        if not np.isfinite(bound) or bound <= 0.0:
            raise ValueError("gradient_bound must be positive and finite")
        return bound * np.asarray(
            [1.0 + self.local_loads[node] for node in sorted(self.graph.nodes())],
            dtype=np.float64,
        )

    def average_local_scale(self, gradient_bound: float = 1.0) -> float:
        """Return the average of :meth:`node_scales`."""
        return float(gradient_bound) * self.average_scale


# Kept for downstream code that used the original routed-certificate name.
RoutingData = TVCertificate


def cut_demand(number_of_nodes: int, subset_size: int) -> float:
    """Return the uniform all-pairs demand separated by a cut."""
    if number_of_nodes < 2:
        raise ValueError("at least two nodes are required")
    if not 0 <= subset_size <= number_of_nodes:
        raise ValueError("subset size is outside the graph")
    return (
        2.0
        * subset_size
        * (number_of_nodes - subset_size)
        / (number_of_nodes * number_of_nodes)
    )


def _representative_subsets(number_of_nodes: int) -> Iterable[frozenset[int]]:
    """Yield one representative from every nontrivial complementary cut pair."""
    other_nodes = range(1, number_of_nodes)
    for size in range(1, number_of_nodes):
        for subset in combinations(other_nodes, size):
            yield frozenset(subset)


def certificate_from_weights(
    graph: nx.Graph,
    weights: Mapping[Edge, float],
    *,
    construction: str = "custom",
    validate_cuts: bool = False,
    maximum_validation_nodes: int = 20,
    tolerance: float = 1e-10,
) -> TVCertificate:
    """Build a weighted-TV certificate from nonnegative edge weights.

    Zero-weight edges are omitted from the online communication support. Full
    cut validation is exponential and is intended for small graphs and tests.
    """
    nodes = _validated_nodes(graph)
    number_of_nodes = len(nodes)
    graph_edges = {canonical_edge(*edge) for edge in graph.edges()}
    canonical_weights: dict[Edge, float] = {}
    for edge, raw_weight in weights.items():
        canonical = canonical_edge(*edge)
        if canonical not in graph_edges:
            raise ValueError(f"weight supplied for nonedge {canonical}")
        value = float(raw_weight)
        if not np.isfinite(value) or value < -tolerance:
            raise ValueError("edge weights must be finite and nonnegative")
        canonical_weights[canonical] = max(value, 0.0)

    support = nx.Graph()
    support.add_nodes_from(nodes)
    support.add_edges_from(
        edge for edge in sorted(graph_edges) if canonical_weights.get(edge, 0.0) > 0.0
    )
    if not nx.is_connected(support):
        raise ValueError("positive-weight correction support must be connected")

    active_weights = {
        canonical_edge(u, v): canonical_weights[canonical_edge(u, v)]
        for u, v in support.edges()
    }
    local_loads = {
        node: number_of_nodes
        * sum(
            active_weights[canonical_edge(node, neighbor)]
            for neighbor in support.neighbors(node)
        )
        for node in nodes
    }
    certificate = TVCertificate(
        graph=support,
        weights=active_weights,
        local_loads=local_loads,
        scale=1.0 + max(local_loads.values()),
        construction=construction,
    )
    if validate_cuts:
        slack = minimum_cut_slack(certificate, maximum_nodes=maximum_validation_nodes)
        if slack < -tolerance:
            raise ValueError(
                f"weights do not dominate all-pairs cut demand: minimum slack {slack}"
            )
    return certificate


def cut_weight(certificate: TVCertificate, subset: Iterable[int]) -> float:
    """Return the certificate capacity crossing one cut."""
    selected = frozenset(subset)
    nodes = set(certificate.graph.nodes())
    if not selected.issubset(nodes):
        raise ValueError("cut contains a node outside the graph")
    return float(
        sum(
            certificate.weights[canonical_edge(u, v)]
            for u, v in certificate.graph.edges()
            if (u in selected) != (v in selected)
        )
    )


def minimum_cut_slack(certificate: TVCertificate, *, maximum_nodes: int = 20) -> float:
    """Enumerate cuts and return capacity minus complete-pair demand."""
    number_of_nodes = certificate.graph.number_of_nodes()
    if number_of_nodes > maximum_nodes:
        raise ValueError(
            "cut enumeration is exponential; increase maximum_nodes explicitly"
        )
    return min(
        cut_weight(certificate, subset) - cut_demand(number_of_nodes, len(subset))
        for subset in _representative_subsets(number_of_nodes)
    )


def is_cut_dominating(
    certificate: TVCertificate,
    *,
    maximum_nodes: int = 20,
    tolerance: float = 1e-10,
) -> bool:
    """Return whether every enumerated cut dominates uniform pair demand."""
    return minimum_cut_slack(certificate, maximum_nodes=maximum_nodes) >= -tolerance


def _cut_rows(
    graph: nx.Graph,
    edges: list[Edge],
) -> tuple[list[FloatArray], list[float]]:
    number_of_nodes = graph.number_of_nodes()
    rows: list[FloatArray] = []
    upper_bounds: list[float] = []
    for subset in _representative_subsets(number_of_nodes):
        row = np.zeros(len(edges), dtype=np.float64)
        for index, (u, v) in enumerate(edges):
            if (u in subset) != (v in subset):
                row[index] = -1.0
        rows.append(row)
        upper_bounds.append(-cut_demand(number_of_nodes, len(subset)))
    return rows, upper_bounds


def exact_cut_dominating_certificate(
    graph: nx.Graph,
    *,
    maximum_nodes: int = 16,
    tolerance: float = 1e-10,
) -> TVCertificate:
    """Minimize the maximum node load under all cut constraints.

    The implementation explicitly enumerates one representative of every
    complementary cut pair, so it is intended for small graph studies.
    """
    nodes = _validated_nodes(graph)
    number_of_nodes = len(nodes)
    if number_of_nodes > maximum_nodes:
        raise ValueError(
            "exact cut-certificate optimization enumerates exponentially many cuts"
        )

    edges = sorted(canonical_edge(*edge) for edge in graph.edges())
    variable_count = len(edges) + 1
    objective = np.zeros(variable_count, dtype=np.float64)
    objective[-1] = 1.0
    rows: list[FloatArray] = []
    upper_bounds: list[float] = []

    for node in nodes:
        row = np.zeros(variable_count, dtype=np.float64)
        for index, edge in enumerate(edges):
            if node in edge:
                row[index] = number_of_nodes
        row[-1] = -1.0
        rows.append(row)
        upper_bounds.append(0.0)

    cut_rows, cut_bounds = _cut_rows(graph, edges)
    for row, bound in zip(cut_rows, cut_bounds, strict=True):
        extended = np.zeros(variable_count, dtype=np.float64)
        extended[:-1] = row
        rows.append(extended)
        upper_bounds.append(bound)

    result = linprog(
        objective,
        A_ub=np.asarray(rows, dtype=np.float64),
        b_ub=np.asarray(upper_bounds, dtype=np.float64),
        bounds=[(0.0, None)] * variable_count,
        method="highs",
    )
    if not result.success:
        raise RuntimeError(f"cut-certificate linear program failed: {result.message}")

    weights = {
        edge: 0.0 if result.x[index] <= tolerance else float(result.x[index])
        for index, edge in enumerate(edges)
    }
    return certificate_from_weights(
        graph,
        weights,
        construction="max-load optimal",
        validate_cuts=True,
        maximum_validation_nodes=maximum_nodes,
        tolerance=max(tolerance, 1e-9),
    )


def exact_total_mass_certificate(
    graph: nx.Graph,
    *,
    maximum_nodes: int = 16,
    tolerance: float = 1e-10,
) -> TVCertificate:
    """Minimize ``sum_e beta_e`` under all cut constraints.

    This objective minimizes the explicit locally-scaled KT topology factor
    ``1 + 2 sum_e beta_e``. Cut enumeration is exponential, so the constructor
    is intended for small graph studies.
    """
    _validated_nodes(graph)
    number_of_nodes = graph.number_of_nodes()
    if number_of_nodes > maximum_nodes:
        raise ValueError("exact mass optimization enumerates exponentially many cuts")
    edges = sorted(canonical_edge(*edge) for edge in graph.edges())
    rows, upper_bounds = _cut_rows(graph, edges)
    result = linprog(
        np.ones(len(edges), dtype=np.float64),
        A_ub=np.asarray(rows, dtype=np.float64),
        b_ub=np.asarray(upper_bounds, dtype=np.float64),
        bounds=[(0.0, None)] * len(edges),
        method="highs",
    )
    if not result.success:
        raise RuntimeError(f"mass-minimization linear program failed: {result.message}")
    weights = {
        edge: 0.0 if result.x[index] <= tolerance else float(result.x[index])
        for index, edge in enumerate(edges)
    }
    return certificate_from_weights(
        graph,
        weights,
        construction="mass optimal",
        validate_cuts=True,
        maximum_validation_nodes=maximum_nodes,
        tolerance=max(tolerance, 1e-9),
    )


def uniform_weight_certificate(
    graph: nx.Graph,
    weight: float = 1.0,
    *,
    validate_cuts: bool = False,
) -> TVCertificate:
    """Use one common positive weight on every communication edge."""
    _validated_nodes(graph)
    value = float(weight)
    if not np.isfinite(value) or value <= 0.0:
        raise ValueError("weight must be positive and finite")
    weights = {canonical_edge(*edge): value for edge in graph.edges()}
    return certificate_from_weights(
        graph,
        weights,
        construction=f"uniform beta={value:g}",
        validate_cuts=validate_cuts,
    )


def unit_weight_certificate(graph: nx.Graph) -> TVCertificate:
    """Return the naive certificate ``beta_e = 1`` on every graph edge."""
    return uniform_weight_certificate(graph, 1.0)


def safe_half_weight_certificate(graph: nx.Graph) -> TVCertificate:
    """Return the universal connected-graph certificate ``beta_e = 1/2``."""
    return uniform_weight_certificate(graph, 0.5)


def all_pairs_shortest_path_routing(graph: nx.Graph) -> TVCertificate:
    """Construct a certificate from deterministic all-pairs shortest paths."""
    nodes = _validated_nodes(graph)
    number_of_nodes = len(nodes)
    counts: dict[Edge, int] = {canonical_edge(*edge): 0 for edge in graph.edges()}
    for source in nodes:
        for target in nodes:
            if source == target:
                continue
            path = nx.shortest_path(graph, source, target)
            for u, v in zip(path[:-1], path[1:], strict=True):
                counts[canonical_edge(u, v)] += 1
    weights = {
        edge: count / (number_of_nodes * number_of_nodes)
        for edge, count in counts.items()
    }
    return certificate_from_weights(
        graph,
        weights,
        construction="shortest-path routing",
    )


def optimal_complete_weights(number_of_nodes: int) -> TVCertificate:
    """Construct optimal weights for a complete graph."""
    if number_of_nodes < 2:
        raise ValueError("at least two nodes are required")
    graph = nx.complete_graph(number_of_nodes)
    weight = 2.0 / (number_of_nodes * number_of_nodes)
    weights = {canonical_edge(*edge): weight for edge in graph.edges()}
    return certificate_from_weights(
        graph, weights, construction="optimal complete weights"
    )


def correction(predictions: ArrayLike, routing: TVCertificate) -> FloatArray:
    """Return the incidence-balanced weighted-TV correction vector."""
    x = np.asarray(predictions, dtype=np.float64)
    number_of_nodes = routing.graph.number_of_nodes()
    if x.shape != (number_of_nodes,):
        raise ValueError(f"predictions must have shape ({number_of_nodes},)")
    corr = np.zeros(number_of_nodes, dtype=np.float64)
    for u_raw, v_raw in routing.graph.edges():
        u, v = canonical_edge(u_raw, v_raw)
        signed = float(np.sign(x[u] - x[v]))
        value = number_of_nodes * routing.weights[(u, v)] * signed
        corr[u] += value
        corr[v] -= value
    return corr


def weighted_total_variation(predictions: ArrayLike, routing: TVCertificate) -> float:
    """Return the weighted graph total variation of scalar predictions."""
    x = np.asarray(predictions, dtype=np.float64)
    return float(
        sum(
            routing.weights[canonical_edge(u, v)] * abs(x[u] - x[v])
            for u, v in routing.graph.edges()
        )
    )


def routed_total_variation(predictions: ArrayLike, routing: TVCertificate) -> float:
    """Backward-compatible alias for :func:`weighted_total_variation`."""
    return weighted_total_variation(predictions, routing)


def average_pairwise_distance(predictions: ArrayLike) -> float:
    x = np.asarray(predictions, dtype=np.float64)
    return float(np.mean(np.abs(x[:, None] - x[None, :])))


def vector_correction(predictions: ArrayLike, routing: TVCertificate) -> FloatArray:
    """Return the incidence-balanced correction for vector predictions."""
    x = np.asarray(predictions, dtype=np.float64)
    number_of_nodes = routing.graph.number_of_nodes()
    if x.ndim != 2 or x.shape[0] != number_of_nodes:
        raise ValueError(f"predictions must have shape ({number_of_nodes}, dimension)")
    corr = np.zeros_like(x, dtype=np.float64)
    for u_raw, v_raw in routing.graph.edges():
        u, v = canonical_edge(u_raw, v_raw)
        delta = x[u] - x[v]
        norm = float(np.linalg.norm(delta))
        if norm == 0.0:
            continue
        value = number_of_nodes * routing.weights[(u, v)] * delta / norm
        corr[u] += value
        corr[v] -= value
    return corr


def weighted_vector_total_variation(
    predictions: ArrayLike, routing: TVCertificate
) -> float:
    """Return weighted graph total variation for vector predictions."""
    x = np.asarray(predictions, dtype=np.float64)
    return float(
        sum(
            routing.weights[canonical_edge(u, v)] * np.linalg.norm(x[u] - x[v])
            for u, v in routing.graph.edges()
        )
    )


def routed_vector_total_variation(
    predictions: ArrayLike, routing: TVCertificate
) -> float:
    """Backward-compatible alias for weighted vector total variation."""
    return weighted_vector_total_variation(predictions, routing)


def average_pairwise_norm(predictions: ArrayLike) -> float:
    """Return the mean all-pairs Euclidean prediction distance."""
    x = np.asarray(predictions, dtype=np.float64)
    if x.ndim != 2:
        raise ValueError("predictions must be a matrix")
    return float(np.mean(np.linalg.norm(x[:, None, :] - x[None, :, :], axis=-1)))


def metropolis_matrix(graph: nx.Graph) -> FloatArray:
    """Return the symmetric doubly stochastic Metropolis matrix of a graph."""
    _validated_nodes(graph)
    number_of_nodes = graph.number_of_nodes()
    matrix = np.zeros((number_of_nodes, number_of_nodes), dtype=np.float64)
    for i, j in graph.edges():
        weight = 1.0 / (1.0 + max(graph.degree(i), graph.degree(j)))
        matrix[i, j] = weight
        matrix[j, i] = weight
    matrix[np.diag_indices(number_of_nodes)] = 1.0 - np.sum(matrix, axis=1)
    if np.any(matrix < -1e-14):
        raise RuntimeError("Metropolis construction produced a negative entry")
    if not np.allclose(matrix, matrix.T, atol=1e-14):
        raise RuntimeError("Metropolis matrix is not symmetric")
    if not np.allclose(np.sum(matrix, axis=0), 1.0, atol=1e-14):
        raise RuntimeError("Metropolis matrix is not doubly stochastic")
    return matrix
