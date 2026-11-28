# Comparator-Adaptive Network Regret Formalization

This directory is a standalone Lean 4 project for the mathematical theory in
`../paper/main.tex`. It contains kernel-checked Lean statements and proofs,
together with a Verso Blueprint that explains the arguments at Mathlib level.

The project is intended to build without proof placeholders, project-local
axioms, unsafe proof escapes, or dependencies beyond the pinned Mathlib and
Verso Blueprint packages. Literature results not available in Mathlib, such as
the existence of bounded-degree expander families, are exposed as explicit
proof-carrying input structures rather than asserted as axioms.

## Contents

- `Core.lean`: the online-learning game, valid plays, causal linear learners,
  regret, and network linearization.
- `Graph.lean`: weighted graph TV, coarea, cut certificates, and the universal
  half-TV bound.
- `Correction.lean`: admissible edge corrections, the TV-penalized loss,
  normalization, and black-box transfer of local learner guarantees.
- `KT.lean`: potential-based and wealth-based KT, regret/conjugate bounds,
  and their locally scaled network guarantees.
- `Counterexamples.lean`: the shared two-node kink construction, lower
  bounds for independent KT and DECO-II/KT, and the KT asymptotics.
- `Topology.lean`: routing, tree, complete-graph, half-edge, and expansion
  certificates.
- `Hilbert.lean`: the real-Hilbert-space extension.
- `Regression.lean`: singleton graph, transfer, and topology checks.
- `Chapters/`: the linked Verso Blueprint statements and proof explanations.

The empirical protocol and plots are reproducible artifacts rather than
mathematical propositions, so they remain in the paper and the existing
experiment code rather than this Lean library.

The communication/computation discussion depends on a concrete distributed
machine model. The library formalizes its combinatorial content—support graphs,
active-edge counts, degrees, and certificate mass—but leaves wall-clock,
message-size, and storage claims as explanatory prose.

## Reading the theorem statements

The main results use the paper's objects directly:

| Paper concept | Lean interface |
| --- | --- |
| Communication graph and known positive bound `G` | `OnlineLearningGame Node` |
| Predictions, convex losses, and valid local subgradients | `game.Play Time` |
| Cumulative network regret against `u` | `play.regret u` |
| Admissible weights supported on the graph | `EdgeCorrection game` |
| Local scale and average scale | `correction.scale i`, `correction.averageScale` |
| Private actions and normalized feedback | `correction.action play`, `correction.feedback play` |
| Realized local regret guarantees | `correction.HasRegretBounds play bound` |
| Causal learners used by the wrapper | `correction.Follows play learner` |
| Proportional-endowment potential-based KT | `IsLocallyScaledKTTrace correction play ε` |
| Proportional-endowment wealth-based KT | `IsLocallyScaledWealthKTTrace correction play ε` |

For example, with the finite node and time types in scope, the main theorem is:

```lean
theorem blackBoxNodewiseTransfer
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) {bound : Node → ℝ → ℝ}
    (hbase : correction.HasRegretBounds play bound) (u : ℝ) :
    play.regret u ≤ average (fun i => bound i (correction.scale i * u))
```

A play carries the global loss assumption and oracle validity once, and a
correction carries support and admissibility once. Its private action is
`λ_i * x_i`; `playedAction_eq` proves that dividing it by `λ_i` recovers the
prediction. `onlineLearnerTransfer` applies the result to causal learners and
checks their unit-feedback requirements automatically.

Both scalar KT variants give `play.regret u ≤ ktEnvelope T ε (correction.averageScale * u)`.
`ktEnvelope` is the explicit square-root/logarithm bound in the paper, including
the constant 24 and the negative endowment correction. The Hilbert extension
uses `game.HilbertPlay Time H` and the same `EdgeCorrection`, with inner
products and norms. The Blueprint also includes supplementary proofs for
radial KT and expansion-based certificates.

The inequalities are pathwise: a play records outcomes, while
`OnlineLinearLearner.predict t` takes only the first `t` feedback values.
This keeps causality explicit without restricting the regret proofs to a
particular adversary or internal learner state. Low-level loss and graph
identities remain available for constructing plays and corrections.

## Build

The project uses Lean, Mathlib, and upstream Verso Blueprint `v4.34.0`.
The checked-in manifest pins the dependency revisions. Build the Lean library
and the Blueprint site with:

```bash
lake build
lake exe vbp build
lake exe vbp check
```

The rendered site is written to `_out/site/html-multi/`. During authoring, run
the Blueprint preview server with:

```bash
lake exe vbp build --serve
```

To render the PDF version (with a `lualatex`-compatible command on `PATH`), run:

```bash
lake exe vbp build --pdf
```

All commands should be run from this `formalization/` directory.
