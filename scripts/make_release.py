from __future__ import annotations

import hashlib
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
NAME = "black_box_edge_corrected_online_learning"

_TRANSIENT_NAMES = {
    ".git",
    "dist",
    ".venv",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".lake",
    ".build",
    "_out",
    ".DS_Store",
}
_TRANSIENT_SUFFIXES = {
    ".aux",
    ".bbl",
    ".bcf",
    ".blg",
    ".fdb_latexmk",
    ".fls",
    ".log",
    ".out",
    ".run.xml",
    ".synctex.gz",
    ".toc",
    "-SAVE-ERROR",
}


def _ignore(directory: str, names: list[str]) -> set[str]:
    base = Path(directory)
    ignored = {name for name in names if name in _TRANSIENT_NAMES}
    ignored.update(name for name in names if name.endswith(".egg-info"))
    relative = base.resolve().relative_to(ROOT.resolve())
    if relative == Path("data"):
        ignored.update(name for name in names if name in {"raw", "cache"})
    if relative == Path("formalization"):
        ignored.update(name for name in names if name == "output")
    for name in names:
        if any(name.endswith(suffix) for suffix in _TRANSIENT_SUFFIXES):
            ignored.add(name)
    return ignored


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def main() -> None:
    DIST.mkdir(exist_ok=True)
    archive = DIST / NAME
    if archive.exists():
        shutil.rmtree(archive)
    shutil.copytree(ROOT, archive, ignore=_ignore)

    manifest_path = archive / "MANIFEST.sha256"
    manifest_path.unlink(missing_ok=True)
    manifest_lines: list[str] = []
    for path in sorted(p for p in archive.rglob("*") if p.is_file()):
        relative = path.relative_to(archive).as_posix()
        manifest_lines.append(f"{_sha256(path)}  {relative}")
    manifest_path.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

    zip_path = shutil.make_archive(
        str(DIST / NAME), "zip", root_dir=DIST, base_dir=NAME
    )
    print(zip_path)


if __name__ == "__main__":
    main()
