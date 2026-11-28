# Manuscript build

The publication source is `main.tex`. The main theorem is the black-box
cut-dominating weighted-TV transfer, while routing is a certificate constructor
and KT is a concrete base-learner corollary.
References are managed by BibTeX with the IEEEtran style. Numerical values
and tables are read from `generated/`, and figures are read from `figures/`.

Build from this directory with:

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

For a clean rebuild:

```bash
latexmk -C main.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The manuscript uses the IEEEtran journal class, `zref-clever` and `zref-check`
for semantic cross-references, and `algorithmicx`/`algpseudocode` for the local
node procedure. Do not edit `generated/` or `figures/` manually; regenerate the
publication artifacts from the repository root with:

```bash
uv run --frozen python -m experiments.make_all
```

To rebuild only the figures from the released numerical results, run:

```bash
uv run --frozen python scripts/replot_from_results.py
```

from the repository root.
