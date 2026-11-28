UV_RUN := uv run --frozen

.PHONY: all sync check hooks lint format-check tex-lint data experiments figures quick-experiments test paper clean dist

all: check experiments paper

sync:
	uv sync --frozen

check: hooks test

hooks:
	$(UV_RUN) prek -a --quiet

lint:
	$(UV_RUN) ruff check .

format-check:
	$(UV_RUN) ruff format --check .

tex-lint:
	cd paper && chktex -q main.tex

data:
	$(UV_RUN) python scripts/download_datasets.py

experiments:
	$(UV_RUN) python -m experiments.make_all

figures:
	$(UV_RUN) python scripts/replot_from_results.py

quick-experiments:
	$(UV_RUN) python -m experiments.make_all --quick --skip-real

test:
	$(UV_RUN) pytest

paper: tex-lint
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
	cd paper && ! grep -E 'undefined references|Citation .* undefined|Reference .* undefined|multiply defined|Overfull \\hbox' main.log

clean:
	cd paper && latexmk -C main.tex
	rm -rf .pytest_cache .ruff_cache experiments/__pycache__ tests/__pycache__

dist: all
	$(UV_RUN) python scripts/make_release.py
