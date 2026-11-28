# Reproducibility guide

## 1. Environment

The reference implementation supports Python 3.11 or newer. The checked-in
`.python-version` selects Python 3.11 for the reference environment, and
`uv.lock` pins the complete dependency graph. Create the environment with:

```bash
uv sync --frozen
```

uv installs the project in editable mode and includes the locked `dev`
dependency group by default. Install the repository hooks once per clone:

```bash
uv run --frozen prek install
```

## 2. Analytic and implementation checks

```bash
make check
```

The tests verify:

- the generic scalar and vector predict/update wrapper interfaces;
- exact forwarding of normalized augmented feedback to arbitrary recording
  learners;
- equivalence of the KT convenience classes and generic wrappers instantiated
  with KT;
- the scalar and radial KT reachable domains;
- scalar and radial KT wealth accounting, including fractional feedback that
  distinguishes realized wealth from the potential;
- the KT one-step potential inequality, including near-boundary states;
- the exact scalar cut characterization and route-induced cut feasibility;
- scalar and vector weighted-TV all-pairs dispersion bounds;
- zero-sum and exact graph-total-variation correction identities;
- nodewise augmented-feedback bounds;
- exact small-graph cut-certificate optimization, including tree optimality and
  a same-support cyclic improvement;
- the one-round network-to-linear certificate on nonsmooth losses;
- the closed-form two-node state-averaging trajectory;
- the effective-eigenvalue construction for a fixed number of gossip steps;
- the LIBSVM parser and preprocessing invariants; and
- agreement between sequential and vectorized experiment implementations.

## 3. Third-party data

The release does not redistribute raw datasets. Download the four LIBSVM
regression files and verify their pinned SHA-256 digests with:

```bash
uv run --frozen python scripts/download_datasets.py
```

The sources, expected shapes, provenance notes, and digests are declared in
`experiments/real_data.py`. Raw files are written to `data/raw/`; deterministic
preprocessing caches are written to `data/cache/`. Both directories are ignored
by version control and excluded from release archives.

Preprocessing is fitted to the complete fixed dataset before online orderings
are sampled. An intercept is appended to each original feature row, and the row
is divided by the larger of its Euclidean norm and one. Labels remain in their
original dataset units. To fit the fixed least-absolute-deviation comparator,
we scale the feature columns and solve the dual linear program with SciPy's
HiGHS solver. We verify that the fitted comparator's mean absolute loss
agrees with the dual optimum and use it for regret evaluation.

## 4. Full experiment suite

```bash
uv run --frozen python -m experiments.make_all
```

A typography-only rebuild does not require the third-party datasets or a new
simulation run. It reconstructs all PDF and PNG figures from the checked-in
numerical outputs:

```bash
uv run --frozen python scripts/replot_from_results.py
```

The plotting configuration embeds TrueType fonts in every PDF figure.

The publication configuration is deterministic apart from platform-level
floating-point differences:

In the adaptive stress test, synthetic absolute-loss suite, and real-data
benchmark, corrected, independent, and centralized methods use wealth-based KT:
`a_t = W_{t-1} S_{t-1} / t`, `W_t = W_{t-1} - <z_t, a_t>`, and
`S_t = S_{t-1} - z_t`, starting from zero state and the specified endowment.
For corrected methods, `a_t` is the unscaled base action and `z_t` is the
normalized augmented feedback. Radial KT uses vector state and scalar wealth.
The fixed state-averaging counterexample uses potential-based KT for every
method. DECO-II/KT retains its potential-based map and state-averaging recursion
throughout, including in the real-data benchmark.

### Independent-KT kink stress test

- two nodes;
- 300 rounds;
- fixed comparator zero;
- node labels and kink locations determined by independent wealth-based KT;
- affine high-node loss with slope `-17/18` and affine low-node loss with
  slope `-1/18` in round one;
- convex low-node loss thereafter with left slope `-1/18`, right slope `1`,
  and a kink at the current low-node prediction;
- the same losses replayed for corrected wealth-based KT, using the
  subgradient at its own prediction and the left slope at a kink.

### Fixed state-averaging counterexample with one gossip step

- two nodes and the matrix `[[19/20, 1/20], [1/20, 19/20]]`;
- 300 rounds;
- the exact gradient sequence `(-17/18, -1/18)`;
- all kink locations precomputed with the potential-based KT prediction map
  from the analytic state trajectory;
- the same frozen losses evaluated against edge-corrected KT,
  DECO-II/KT (one gossip step), independent KT, and centralized KT;
- potential-based KT predictions for all four methods, reproducing the
  analytic construction and its state-versus-prediction separation.

The raw output records both full network regret and average local regret, making
the benchmark separation directly auditable.

### Heterogeneous scalar absolute losses

- eight nodes;
- 12,000 rounds;
- seeds `0,...,4`;
- the same target tensor reused across routing choices within a seed;
- optimal complete-graph and path-induced tree certificates, plus
  shortest-path, total-mass-optimal, and uniform half-weight certificates on
  the same `K4,4` support;
- independent local KT and centralized KT references.

### Real-world online regression

- datasets: `cadata`, `cpusmall`, `space_ga`, and `abalone`;
- ten nodes;
- seeds `0,...,4`;
- one shuffled pass per seed, with only an incomplete final batch discarded;
- absolute loss and the full `N x N` cross-evaluation matrix each round;
- one common KT endowment of 1 for all KT methods;
- the symmetric Metropolis matrix of `K5,5` for DECO-II/KT, D-OGD, and D-AdaGrad;
- D-OGD and D-AdaGrad stepsize sweeps over 51 logarithmically spaced values
  from `10^-3` to `10^7` (including `1`), with the hindsight
  D-OGD choice reported only as a nondeployable sensitivity diagnostic.

The corrected methods instantiate the generic vector wrapper with wealth-based
radial KT with weights that minimize the maximum node load on `K5,5` and
the optimal weights on the complete graph. The comparison methods are radial DECO-II/KT
(one gossip step), independent radial KT, D-OGD, coordinatewise D-AdaGrad, a
centralized radial KT oracle, and the diagnostic hindsight-selected D-OGD result.

## 5. Generated outputs

The command regenerates at least the following publication artifacts:

```text
results/raw/adaptive_kink_stress.csv
results/raw/gossip_counterexample.csv
results/raw/gossip_counterexample_terminal.csv
results/raw/absolute_heterogeneity.npz
results/raw/absolute_summary.csv
results/raw/terminal_metrics.csv
results/raw/real_world_trajectories.csv.gz
results/raw/real_world_terminal.csv
results/raw/real_world_tuning.csv
results/raw/real_world_metadata.csv
results/raw/real_world_plot_summary.csv
results/figures/*.pdf
results/figures/*.png
paper/figures/*.pdf
paper/figures/*.png
paper/generated/*.tex
```

Generated LaTeX inputs and figures are not edited by hand. The numerical suite
writes CSV floating-point values with stable formatting and gzip compression at
a fixed level. Figure PDF metadata may still contain renderer timestamps, so
byte-for-byte figure hashes can differ across platforms even when the numerical
arrays agree.

A reduced offline smoke suite is available as:

```bash
uv run --frozen python -m experiments.make_all --quick --skip-real
```

It overwrites synthetic generated artifacts with reduced horizons. Run the full
command again before creating a publication release.

## 6. Paper build

```bash
cd paper
latexmk -C main.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The source uses the IEEEtran journal layout, `algorithmicx`/`algpseudocode` for
the node-local algorithm, and `zref-clever` plus `zref-check` for semantic
cross-references.

## 7. Clean release archive

After the full experiments, tests, and paper build:

```bash
make dist
```

The release builder excludes raw datasets, preprocessing caches, virtual
environments, interpreter caches, test caches, and LaTeX intermediates. It
retains the generated numerical results, figures, source, tests, and compiled
paper and writes `MANIFEST.sha256` inside the archive.
