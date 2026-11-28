import networkx as nx
import numpy as np

from experiments.algorithms import VectorEdgeCorrectedKT
from experiments.routing import (
    all_pairs_shortest_path_routing,
    average_pairwise_norm,
    exact_total_mass_certificate,
    vector_correction,
    weighted_vector_total_variation,
)


def test_vector_tv_and_correction_identity() -> None:
    rng = np.random.default_rng(31)
    certificate = exact_total_mass_certificate(nx.complete_bipartite_graph(3, 3))
    for _ in range(40):
        actions = rng.normal(size=(6, 5))
        total_variation = weighted_vector_total_variation(actions, certificate)
        assert average_pairwise_norm(actions) <= total_variation + 1e-12
        corr = vector_correction(actions, certificate)
        np.testing.assert_allclose(np.sum(corr, axis=0), 0.0, atol=1e-12)
        identity = float(np.sum(corr * actions) / 6.0)
        assert abs(identity - total_variation) <= 1e-11
        for node in range(6):
            assert np.linalg.norm(corr[node]) <= certificate.local_loads[node] + 1e-12


def test_vector_one_round_certificate_with_gradient_bound() -> None:
    rng = np.random.default_rng(12)
    certificate = all_pairs_shortest_path_routing(nx.path_graph(5))
    gradient_bound = 1.8
    learner = VectorEdgeCorrectedKT(
        certificate,
        dimension=4,
        endowment=2.0,
        gradient_bound=gradient_bound,
    )
    comparator = rng.normal(size=4)
    for _ in range(80):
        actions = learner.predict()
        features = rng.normal(size=(5, 4))
        features /= np.maximum(np.linalg.norm(features, axis=1, keepdims=True), 1.0)
        features *= gradient_bound
        labels = rng.normal(size=5)
        local_predictions = np.sum(actions * features, axis=1)
        gradients = np.sign(local_predictions - labels)[:, None] * features
        cross = actions @ features.T
        network_loss = float(np.mean(np.abs(cross - labels[None, :])))
        comparator_loss = float(np.mean(np.abs(features @ comparator - labels)))
        regret = network_loss - comparator_loss
        learner.update(gradients)
        assert learner.auxiliary_linear_loss(comparator) + 1e-11 >= regret
