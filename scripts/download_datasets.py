#!/usr/bin/env python3
"""Download and checksum the real-world LIBSVM regression datasets."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.real_data import DATASETS, download_dataset  # noqa: E402


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "names",
        nargs="*",
        metavar="DATASET",
        help="datasets to download (default: all)",
    )
    parser.add_argument(
        "--raw-directory",
        type=Path,
        default=ROOT / "data" / "raw",
    )
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    names = args.names or list(DATASETS)
    unknown = sorted(set(names).difference(DATASETS))
    if unknown:
        parser.error("unknown dataset: " + ", ".join(unknown))
    for name in names:
        path = download_dataset(name, args.raw_directory, force=args.force)
        print(f"verified {name}: {path}")


if __name__ == "__main__":
    main()
