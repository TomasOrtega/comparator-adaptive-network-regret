import networkx as nx

from experiments.routing import all_pairs_shortest_path_routing
from experiments.simulate import run_kink_stress


def test_pathwise_certificate_on_kink_stress() -> None:
    routing = all_pairs_shortest_path_routing(nx.path_graph(2))
    data = run_kink_stress(routing, horizon=100)
    corrected = data[data["algorithm"] == "Edge-corrected KT"]
    assert corrected["certificate_gap"].min() >= -1e-10
