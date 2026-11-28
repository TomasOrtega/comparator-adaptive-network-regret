from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path

import pytest

PAPER = Path(__file__).resolve().parents[1] / "paper"


@pytest.mark.skipif(
    any(shutil.which(tool) is None for tool in ("latexmk", "pdflatex", "bibtex")),
    reason="latexmk, pdfLaTeX, and BibTeX are required",
)
def test_paper_build_resolves_references(tmp_path: Path) -> None:
    result = subprocess.run(
        [
            "latexmk",
            "-pdf",
            "-interaction=nonstopmode",
            "-halt-on-error",
            f"-outdir={tmp_path}",
            "main.tex",
        ],
        cwd=PAPER,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    log = (tmp_path / "main.log").read_text()
    assert not re.search(
        r"undefined references|Citation .* undefined|Reference .* undefined"
        r"|multiply defined|Overfull \\hbox",
        log,
    )
