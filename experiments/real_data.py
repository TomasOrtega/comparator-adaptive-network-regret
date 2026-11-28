"""Real-world regression datasets and deterministic preprocessing.

The publication suite uses the four LIBSVM regression datasets employed in the
original DECO experiments. Raw files are downloaded separately and are not
vendored in release archives. Every feature row is augmented with an intercept
and divided by the larger of its Euclidean norm and one. Labels remain in their
original dataset units.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
from typing import Mapping
import urllib.request

import numpy as np
from numpy.typing import NDArray
from scipy.optimize import linprog

FloatArray = NDArray[np.float64]


@dataclass(frozen=True)
class DatasetSpec:
    name: str
    rows: int
    features: int
    sha256: str
    source_url: str
    provenance: str


_BASE = "https://www.csie.ntu.edu.tw/~cjlin/libsvmtools/datasets/regression"
DATASETS: Mapping[str, DatasetSpec] = {
    "cadata": DatasetSpec(
        name="cadata",
        rows=20_640,
        features=8,
        sha256="4b98406f0239b753384ebb477f90ab0621d287108a408743181f12395bf5ae05",
        source_url=f"{_BASE}/cadata",
        provenance="California housing data distributed through StatLib/LIBSVM",
    ),
    "cpusmall": DatasetSpec(
        name="cpusmall",
        rows=8_192,
        features=12,
        sha256="2b58ea931ae37dfede75e45e15b8f797eee01f229f2c8c66b70f820a55a65eab",
        source_url=f"{_BASE}/cpusmall",
        provenance="Computer activity data distributed through DELVE/LIBSVM",
    ),
    "space_ga": DatasetSpec(
        name="space_ga",
        rows=3_107,
        features=6,
        sha256="c9f1f94f6b00c1726012d0483f0278e40e8873b20d5299dc65abd2316c7d4053",
        source_url=f"{_BASE}/space_ga",
        provenance="Space GA data distributed through StatLib/LIBSVM",
    ),
    "abalone": DatasetSpec(
        name="abalone",
        rows=4_177,
        features=8,
        sha256="b4b37cab1676dc8a782a9bbbcb620ec3b48b3f651ecfaba24ff53a55ec357523",
        source_url=f"{_BASE}/abalone",
        provenance="UCI Abalone data in LIBSVM regression format",
    ),
}


@dataclass(frozen=True)
class PreparedDataset:
    name: str
    features: FloatArray
    labels: FloatArray
    baseline_mae: float
    comparator: FloatArray
    comparator_mae: float

    @property
    def rows(self) -> int:
        return int(self.features.shape[0])

    @property
    def dimension(self) -> int:
        return int(self.features.shape[1])


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def download_dataset(name: str, raw_directory: Path, force: bool = False) -> Path:
    """Download one dataset and verify its exact SHA-256 digest."""
    if name not in DATASETS:
        raise KeyError(f"unknown dataset: {name}")
    spec = DATASETS[name]
    raw_directory.mkdir(parents=True, exist_ok=True)
    destination = raw_directory / name
    if destination.exists() and not force:
        if sha256_file(destination) == spec.sha256:
            return destination
        raise RuntimeError(
            f"{destination} exists but has an unexpected checksum; use --force"
        )
    temporary = destination.with_suffix(".download")
    with urllib.request.urlopen(spec.source_url, timeout=120) as response:  # noqa: S310
        temporary.write_bytes(response.read())
    observed = sha256_file(temporary)
    if observed != spec.sha256:
        temporary.unlink(missing_ok=True)
        raise RuntimeError(
            f"checksum mismatch for {name}: expected {spec.sha256}, got {observed}"
        )
    temporary.replace(destination)
    return destination


def parse_libsvm_dense(
    path: Path, feature_count: int | None = None
) -> tuple[FloatArray, FloatArray]:
    """Parse a LIBSVM regression file into dense features and labels."""
    labels: list[float] = []
    sparse_rows: list[list[tuple[int, float]]] = []
    largest_index = 0
    with path.open("r", encoding="utf-8") as handle:
        for line_number, raw_line in enumerate(handle, start=1):
            line = raw_line.strip()
            if not line:
                continue
            tokens = line.split()
            try:
                labels.append(float(tokens[0]))
            except ValueError as error:
                raise ValueError(f"invalid label on line {line_number}") from error
            row: list[tuple[int, float]] = []
            for token in tokens[1:]:
                if ":" not in token:
                    raise ValueError(f"invalid feature token on line {line_number}")
                index_text, value_text = token.split(":", maxsplit=1)
                index = int(index_text)
                if index < 1:
                    raise ValueError("LIBSVM feature indices must be positive")
                value = float(value_text)
                row.append((index - 1, value))
                largest_index = max(largest_index, index)
            sparse_rows.append(row)
    dimension = feature_count or largest_index
    if largest_index > dimension:
        raise ValueError(
            f"file uses feature index {largest_index}, beyond requested {dimension}"
        )
    matrix = np.zeros((len(labels), dimension), dtype=np.float64)
    for row_index, entries in enumerate(sparse_rows):
        for column, value in entries:
            matrix[row_index, column] = value
    return matrix, np.asarray(labels, dtype=np.float64)


def preprocess_regression(
    features: FloatArray,
    labels: FloatArray,
) -> tuple[FloatArray, FloatArray, float]:
    """Append an intercept, row-normalize features, and retain raw labels."""
    x = np.asarray(features, dtype=np.float64)
    y = np.asarray(labels, dtype=np.float64)
    if x.ndim != 2 or y.ndim != 1 or x.shape[0] != y.shape[0]:
        raise ValueError("incompatible regression arrays")
    augmented = np.concatenate([x, np.ones((x.shape[0], 1), dtype=np.float64)], axis=1)
    safe_norms = np.maximum(np.linalg.norm(augmented, axis=1), 1.0)
    normalized = augmented / safe_norms[:, None]
    baseline_mae = float(np.mean(np.abs(y - np.median(y))))
    return normalized, y.copy(), baseline_mae


def least_absolute_deviation(
    features: FloatArray,
    labels: FloatArray,
    *,
    tolerance: float = 1e-8,
) -> tuple[FloatArray, float]:
    """Compute the offline LAD comparator via its box-constrained dual."""
    x = np.asarray(features, dtype=np.float64)
    y = np.asarray(labels, dtype=np.float64)
    if x.ndim != 2 or y.shape != (x.shape[0],) or not y.size:
        raise ValueError("incompatible LAD arrays")
    column_scales = np.max(np.abs(x), axis=0)
    column_scales[column_scales == 0] = 1.0
    # Maximize yᵀs subject to Xᵀs = 0 and |sᵢ| ≤ 1.
    fit = linprog(
        -y,
        A_eq=(x / column_scales).T,
        b_eq=np.zeros(x.shape[1]),
        bounds=(-1.0, 1.0),
        method="highs",
    )
    if not fit.success:
        raise RuntimeError(f"LAD optimization failed: {fit.message}")
    # Equality marginals for the minimized dual recover the primal coefficients.
    comparator = -fit.eqlin.marginals / column_scales
    mae = float(np.mean(np.abs(x @ comparator - y)))
    if not np.isclose(mae, -fit.fun / y.size, rtol=tolerance, atol=tolerance):
        raise RuntimeError("LAD primal and dual losses disagree")
    return comparator, mae


def load_prepared_dataset(
    name: str,
    raw_directory: Path,
    cache_directory: Path,
) -> PreparedDataset:
    """Load, preprocess, and cache one real-world regression dataset."""
    if name not in DATASETS:
        raise KeyError(f"unknown dataset: {name}")
    spec = DATASETS[name]
    raw_path = raw_directory / name
    if not raw_path.exists():
        raise FileNotFoundError(
            f"missing {raw_path}; run "
            "uv run --frozen python scripts/download_datasets.py first"
        )
    observed = sha256_file(raw_path)
    if observed != spec.sha256:
        raise RuntimeError(
            f"checksum mismatch for {name}: expected {spec.sha256}, got {observed}"
        )
    cache_directory.mkdir(parents=True, exist_ok=True)
    cache_path = cache_directory / f"{name}_prepared.npz"
    preprocessing_version = 4
    if cache_path.exists():
        cached = np.load(cache_path)
        cached_version = (
            int(cached["preprocessing_version"])
            if "preprocessing_version" in cached
            else -1
        )
        if (
            str(cached["raw_sha256"].item()) == spec.sha256
            and cached_version == preprocessing_version
        ):
            return PreparedDataset(
                name=name,
                features=np.asarray(cached["features"], dtype=np.float64),
                labels=np.asarray(cached["labels"], dtype=np.float64),
                baseline_mae=float(cached["baseline_mae"]),
                comparator=np.asarray(cached["comparator"], dtype=np.float64),
                comparator_mae=float(cached["comparator_mae"]),
            )
    raw_features, raw_labels = parse_libsvm_dense(raw_path, spec.features)
    if raw_features.shape[0] != spec.rows:
        raise RuntimeError(
            f"{name} has {raw_features.shape[0]} rows, expected {spec.rows}"
        )
    features, labels, baseline_mae = preprocess_regression(raw_features, raw_labels)
    comparator, comparator_mae = least_absolute_deviation(features, labels)
    np.savez_compressed(
        cache_path,
        raw_sha256=np.asarray(spec.sha256),
        preprocessing_version=preprocessing_version,
        features=features,
        labels=labels,
        baseline_mae=baseline_mae,
        comparator=comparator,
        comparator_mae=comparator_mae,
    )
    return PreparedDataset(
        name=name,
        features=features,
        labels=labels,
        baseline_mae=baseline_mae,
        comparator=comparator,
        comparator_mae=comparator_mae,
    )


def shuffled_batches(
    dataset: PreparedDataset,
    number_of_nodes: int,
    seed: int,
    maximum_rounds: int | None = None,
) -> tuple[FloatArray, FloatArray]:
    """Return one shuffled pass arranged as ``round x node x feature``."""
    if number_of_nodes < 2:
        raise ValueError("at least two nodes are required")
    rng = np.random.default_rng(seed)
    order = rng.permutation(dataset.rows)
    horizon = dataset.rows // number_of_nodes
    if maximum_rounds is not None:
        horizon = min(horizon, maximum_rounds)
    used = order[: horizon * number_of_nodes]
    features = dataset.features[used].reshape(
        horizon, number_of_nodes, dataset.dimension
    )
    labels = dataset.labels[used].reshape(horizon, number_of_nodes)
    return features, labels
