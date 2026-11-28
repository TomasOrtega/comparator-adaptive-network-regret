import networkx as nx
import numpy as np

from experiments.routing import (
    all_pairs_shortest_path_routing,
    average_pairwise_distance,
    correction,
    exact_cut_dominating_certificate,
    exact_total_mass_certificate,
    is_cut_dominating,
    optimal_complete_weights,
    safe_half_weight_certificate,
    unit_weight_certificate,
    weighted_total_variation,
)


def test_cut_domination_and_correction_identity() -> None:
    rng = np.random.default_rng(7)
    certificate = all_pairs_shortest_path_routing(nx.path_graph(8))
    for _ in range(100):
        x = rng.normal(size=8)
        tv = weighted_total_variation(x, certificate)
        assert average_pairwise_distance(x) <= tv + 1e-12
        corr = correction(x, certificate)
        assert abs(np.sum(corr)) <= 1e-12
        assert abs(np.dot(corr, x) / 8.0 - tv) <= 1e-11
        for node in range(8):
            assert abs(corr[node]) <= certificate.local_loads[node] + 1e-12


def test_complete_average_and_max_scale_coincide() -> None:
    certificate = optimal_complete_weights(10)
    expected = 3.0 - 2.0 / 10.0
    assert abs(certificate.scale - expected) <= 1e-14
    assert abs(certificate.average_scale - expected) <= 1e-14


def test_path_and_star_local_average_scales_for_eight_nodes() -> None:
    path = all_pairs_shortest_path_routing(nx.path_graph(8))
    star = all_pairs_shortest_path_routing(nx.star_graph(7))
    assert abs(path.scale - 8.75) <= 1e-14
    assert abs(star.scale - 13.25) <= 1e-14
    assert abs(path.average_scale - 6.25) <= 1e-14
    assert abs(star.average_scale - 4.0625) <= 1e-14
    assert path.directed_words_per_round == 14
    assert star.directed_words_per_round == 14


def test_mass_optimal_certificate_improves_routing_on_k44() -> None:
    graph = nx.complete_bipartite_graph(4, 4)
    routed = all_pairs_shortest_path_routing(graph)
    maximum_load_optimal = exact_cut_dominating_certificate(graph)
    mass_optimal = exact_total_mass_certificate(graph)
    assert is_cut_dominating(routed)
    assert is_cut_dominating(maximum_load_optimal)
    assert is_cut_dominating(mass_optimal)
    assert abs(routed.average_scale - 3.5) <= 1e-12
    assert abs(mass_optimal.average_scale - 3.0) <= 1e-10
    assert mass_optimal.average_scale < routed.average_scale
    assert maximum_load_optimal.scale <= routed.scale + 1e-10


def test_naive_unit_weights_are_valid_but_conservative() -> None:
    graph = nx.complete_bipartite_graph(4, 4)
    unit = unit_weight_certificate(graph)
    half = safe_half_weight_certificate(graph)
    optimal = exact_total_mass_certificate(graph)
    assert is_cut_dominating(unit)
    assert is_cut_dominating(half)
    assert unit.average_scale == 1.0 + 2.0 * graph.number_of_edges()
    assert half.average_scale == 1.0 + graph.number_of_edges()
    assert unit.average_scale > half.average_scale > optimal.average_scale
    np.testing.assert_allclose(unit.node_scales(2.0), 66.0)
