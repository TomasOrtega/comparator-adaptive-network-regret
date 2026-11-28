import inspect
from pathlib import Path
import sys

import matplotlib.pyplot as plt
import networkx as nx
import numpy as np
import pandas as pd

import experiments.make_all as make_all
import experiments.real_world as real_world
import scripts.download_datasets as download_datasets
from experiments.algorithms import DecentralizedAdaGrad, DecentralizedOGD
from experiments.real_data import (
    PreparedDataset,
    least_absolute_deviation,
    parse_libsvm_dense,
    preprocess_regression,
)
from experiments.real_world import (
    DEFAULT_INITIAL_STEPS,
    RealWorldResult,
    run_real_world_suite,
)
from experiments.real_world_plotting import (
    CUMULATIVE_NETWORK_MAE_LABEL,
    TERMINAL_NETWORK_MAE_LABEL,
    plot_real_world_mae,
)
from experiments.routing import metropolis_matrix


def test_default_initial_step_sweep_spans_requested_range() -> None:
    assert DEFAULT_INITIAL_STEPS[0] == 1e-3
    assert DEFAULT_INITIAL_STEPS[-1] == 1e7
    assert 1.0 in DEFAULT_INITIAL_STEPS
    assert len(DEFAULT_INITIAL_STEPS) == 51
    np.testing.assert_allclose(np.diff(np.log10(DEFAULT_INITIAL_STEPS)), 0.2)


def test_real_world_kt_initial_wealth_defaults_to_one() -> None:
    assert getattr(real_world, "DEFAULT_KT_ENDOWMENT", None) == 1.0
    assert getattr(make_all, "DEFAULT_KT_ENDOWMENT", None) == 1.0
    parameter = inspect.signature(run_real_world_suite).parameters["kt_endowment"]
    assert parameter.default == 1.0


def test_real_world_sweep_limits_axis_and_omits_static_median() -> None:
    datasets = ("one", "two", "three", "four")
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
                "mean": 7.0 if method == fixed_methods[0] else 3.0,
                "standard_error": 0.0,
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
                "standard_error": 0.0,
            }
            for dataset in datasets
            for algorithm, means in (
                ("D-OGD", (1.0, 4.0, 6.0)),
                ("D-AdaGrad", (2.0, 5.0, 8.0)),
            )
            for step, mean in zip((1e-3, 1.0, 1e7), means, strict=True)
        ]
    )

    figure = plot_real_world_mae(summary, tuning, datasets)
    for axis in figure.axes:
        np.testing.assert_allclose(axis.lines[0].get_ydata(), 7.0)
        assert len(axis.collections[0].get_paths()) == 1
        np.testing.assert_allclose(
            axis.collections[0].get_paths()[0].vertices[:, 1], 7.0
        )
        for line in axis.lines[1:5]:
            np.testing.assert_allclose(line.get_ydata(), 3.0)
        np.testing.assert_allclose(axis.lines[-2].get_ydata(), [1.0, 4.0, 6.0])
        np.testing.assert_allclose(axis.lines[-1].get_ydata(), [2.0, 5.0, 8.0])
        assert axis.get_ylim()[1] == 5.0
    labels = [
        text.get_text() for legend in figure.legends for text in legend.get_texts()
    ]
    figure_labels = [text.get_text() for text in figure.texts]
    plt.close(figure)

    assert "DECO-II/KT (one gossip step)" in labels
    assert "Static-median baseline" not in labels
    assert TERMINAL_NETWORK_MAE_LABEL in figure_labels
    assert all("original label units" not in label for label in figure_labels)
    assert "original label units" not in CUMULATIVE_NETWORK_MAE_LABEL


def test_libsvm_parser_and_preprocessing(tmp_path: Path) -> None:
    path = tmp_path / "tiny.libsvm"
    path.write_text(
        "1 1:2 3:1\n-1 2:4\n0 1:-2 2:1 3:3\n",
        encoding="utf-8",
    )
    features, labels = parse_libsvm_dense(path, feature_count=3)
    assert features.shape == (3, 3)
    np.testing.assert_allclose(labels, [1.0, -1.0, 0.0])
    processed, retained_labels, baseline = preprocess_regression(features, labels)
    assert processed.shape == (3, 4)
    assert np.max(np.linalg.norm(processed, axis=1)) <= 1.0 + 1e-12
    np.testing.assert_allclose(retained_labels, labels)
    assert baseline == np.mean(np.abs(labels - np.median(labels)))
    comparator, mae = least_absolute_deviation(processed, retained_labels)
    assert comparator.shape == (4,)
    assert np.isfinite(mae)
    assert mae >= 0.0


def test_lad_recovers_group_medians_with_a_small_feature() -> None:
    group = np.array([-1, -1, -1, 1, 1, 1])
    features = np.column_stack((group * 1e-9, np.ones(6), np.zeros(6)))
    labels = np.array([-1.0, -1.0, 5.0, 1.0, 1.0, 7.0])

    comparator, mae = least_absolute_deviation(features, labels)

    np.testing.assert_allclose(features @ comparator, group)
    np.testing.assert_allclose(mae, 2.0)


def test_real_world_protocol_smoke() -> None:
    rng = np.random.default_rng(4)
    raw = rng.normal(size=(80, 4))
    labels = raw @ np.array([0.4, -0.2, 0.1, 0.3]) + 0.1 * rng.normal(size=80)
    features, retained_labels, baseline = preprocess_regression(raw, labels)
    comparator, comparator_mae = least_absolute_deviation(features, retained_labels)
    dataset = PreparedDataset(
        name="tiny",
        features=features,
        labels=retained_labels,
        baseline_mae=baseline,
        comparator=comparator,
        comparator_mae=comparator_mae,
    )
    result = run_real_world_suite(
        {"tiny": dataset},
        number_of_nodes=10,
        seeds=[0],
        maximum_rounds=8,
        ogd_steps=(0.3, 1.0),
        kt_endowment=3.0,
    )
    assert not result.terminal.empty
    methods = set(result.terminal["method"])
    assert "Edge-corrected KT (K5,5)" in methods
    assert "Edge-corrected KT (path)" not in methods
    metadata = result.metadata.iloc[0]
    assert metadata["bipartite_topology"] == "K5,5"
    assert metadata["bipartite_construction"] == "max-load optimal"
    np.testing.assert_allclose(metadata["bipartite_scale"], 3.0, atol=1e-12)
    assert metadata["bipartite_vector_messages"] == 50
    gaps = result.trajectories["certificate_gap"].dropna()
    assert gaps.min() >= -1e-10
    assert set(result.tuning["algorithm"]) == {"D-AdaGrad", "D-OGD"}
    assert set(result.tuning["initial_step"]) == {0.3, 1.0}
    assert (result.tuning["standard_error"] == 0.0).all()


def test_real_world_baselines_share_complete_bipartite_graph(monkeypatch) -> None:
    labels = np.linspace(-1.0, 1.0, 20)
    reference_loss = float(np.mean(np.abs(labels)))
    dataset = PreparedDataset(
        name="tiny",
        features=np.full((20, 2), 0.5),
        labels=labels,
        baseline_mae=reference_loss,
        comparator=np.zeros(2),
        comparator_mae=reference_loss,
    )
    observed_specs: list[real_world.MethodSpec] = []
    run_one_method = real_world._run_one_method

    def capture_method(spec, *args, **kwargs):
        observed_specs.append(spec)
        return run_one_method(spec, *args, **kwargs)

    monkeypatch.setattr(real_world, "_run_one_method", capture_method)
    result = run_real_world_suite({"tiny": dataset}, seeds=[0], ogd_steps=(0.3, 1.0))
    expected_graph = nx.complete_bipartite_graph(5, 5)
    expected_matrix = metropolis_matrix(expected_graph)
    corrected = next(
        spec for spec in observed_specs if spec.name == "Edge-corrected KT (K5,5)"
    ).factory()
    assert set(corrected.routing.graph.edges()) == set(expected_graph.edges())
    families = {
        "DECO-II/KT",
        "D-OGD",
        "D-AdaGrad",
        "D-OGD sweep",
        "D-AdaGrad sweep",
        "D-OGD hindsight",
    }
    baselines = [spec for spec in observed_specs if spec.family in families]
    assert len(baselines) == 8
    assert {spec.family for spec in baselines} == families
    for spec in baselines:
        learner = spec.factory()
        np.testing.assert_array_equal(learner.mixing_matrix, expected_matrix)
        np.testing.assert_array_equal(learner.effective_matrix, expected_matrix)
        assert learner.mixing_matrix[0, 5] > 0.0
        assert learner.mixing_matrix[0, 1] == 0.0
        assert learner.gossip_steps == 1
        assert spec.directed_vector_messages == 50
        assert spec.communication.endswith("on K5,5 edges")
    messages = result.terminal.loc[
        result.terminal["family"].isin(families),
        "directed_vector_messages_per_round",
    ]
    assert (messages == 50).all()
    assert not any(column.startswith("path_") for column in result.metadata)


def test_coordinatewise_adagrad_is_distinct_from_scalar_schedule() -> None:
    matrix = np.eye(2, dtype=np.float64)
    adagrad = DecentralizedAdaGrad(matrix, dimension=2, initial_step=1.0)
    ogd = DecentralizedOGD(matrix, dimension=2, initial_step=1.0)
    gradients = np.asarray([[0.8, 0.2], [0.1, 0.9]], dtype=np.float64)
    np.testing.assert_allclose(adagrad.predict(), ogd.predict())
    adagrad.update(gradients)
    ogd.update(gradients)
    assert adagrad.accumulated_squared_gradient.shape == (2, 2)
    assert not np.allclose(adagrad.predict(), ogd.predict())


def test_real_world_artifacts_include_only_dataset_table(
    tmp_path: Path, monkeypatch
) -> None:
    metadata = pd.DataFrame(
        [
            {
                "dataset": "tiny",
                "examples": 80,
                "dimension_with_intercept": 5,
                "rounds_per_seed": 8,
                "median_baseline_mae": 0.6,
                "offline_lad_mae": 0.4,
            }
        ]
    )
    result = RealWorldResult(
        trajectories=pd.DataFrame({"certificate_gap": [0.0]}),
        terminal=pd.DataFrame(),
        tuning=pd.DataFrame(),
        metadata=metadata,
    )
    monkeypatch.setattr(make_all, "DATASETS", {"tiny": object()})
    monkeypatch.setattr(make_all, "PAPER_GENERATED", tmp_path)

    make_all._write_real_world_artifacts(result, 5, 1, 3.0)

    assert not (tmp_path / "real_world_table.tex").exists()
    dataset_row = (
        (tmp_path / "real_world_dataset_table.tex").read_text().splitlines()[5]
    )
    assert dataset_row.endswith(r"\\")


def test_dataset_downloader_defaults_to_all_datasets(
    tmp_path: Path, monkeypatch
) -> None:
    downloaded = []

    def fake_download(name: str, raw_directory: Path, force: bool = False) -> Path:
        downloaded.append((name, raw_directory, force))
        return raw_directory / name

    monkeypatch.setattr(download_datasets, "download_dataset", fake_download)
    monkeypatch.setattr(
        sys,
        "argv",
        ["download_datasets.py", "--raw-directory", str(tmp_path)],
    )

    download_datasets.main()

    assert [name for name, _, _ in downloaded] == list(download_datasets.DATASETS)
