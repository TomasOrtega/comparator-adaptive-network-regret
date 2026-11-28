import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Core

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Losses, Regret, and the Black-Box Interface" =>

This chapter formalizes the analytic setup from the paper's problem setup (`sec:model`).  The
Lean interface separates the online-learning game, a realized play, and a
causal learner. A play carries the loss and oracle assumptions once. The
regret inequalities apply to every valid play, including plays arising from
adaptive losses; causal learners see only earlier feedback.

Throughout, the node type is an arbitrary nonempty finite type $`\iota` and
$`N=|\iota|`.  This is definitionally more convenient than fixing
$`\operatorname{Fin} N`, while specializing to $`\operatorname{Fin} N`
recovers the notation in the manuscript. Nonemptiness means $`N\ge1`,
including a network with one node.

:::definition "finite_average" (lean := "ComparatorAdaptiveNetworkRegret.nodeCount, ComparatorAdaptiveNetworkRegret.average")
For $`f:\iota\to\mathbb R`, write
$$`
  \operatorname{avg}(f)=\frac{1}{N}\sum_{i\in\iota}f_i.
`
The hypothesis that $`\iota` is nonempty is recorded whenever division by
$`N` must be cancelled.  Finite sums use `Finset.univ`, so all later
reindexing is ordinary `Finset` algebra.
:::

:::definition "complete_disagreement" (uses := "finite_average") (lean := "ComparatorAdaptiveNetworkRegret.completeDisagreement")
For a scalar prediction profile $`x:\iota\to\mathbb R`, the ordered all-pairs
disagreement is
$$`
  D_N(x)=\frac{1}{N^2}\sum_{i\in\iota}\sum_{j\in\iota}|x_i-x_j|.
`
Both orders of each distinct pair are retained.  This convention is the source
of the factor $`2/N^2` in every cut demand later in the Blueprint.
:::

:::definition "network_regret" (uses := "finite_average") (lean := "ComparatorAdaptiveNetworkRegret.networkRoundRegret, ComparatorAdaptiveNetworkRegret.networkRegret")
Let $`\ell_{j,t}:\mathbb R\to\mathbb R` be the loss at node $`j` and round
$`t`, and let $`x_{i,t}` be node $`i`'s prediction.  Against a common
comparator $`u`, define
$$`
 r_t^{\mathrm{net}}(u)
 =\frac{1}{N^2}\sum_{i,j}
   \bigl(\ell_{j,t}(x_{i,t})-\ell_{j,t}(u)\bigr),
 \qquad
 R_T^{\mathrm{net}}(u)=\sum_{t<T}r_t^{\mathrm{net}}(u).
`
Lean uses an arbitrary finite time type for a realized trace and therefore
does not bake a one-based round convention into the definition.
:::

:::definition "subgradient_predicate" (lean := "ComparatorAdaptiveNetworkRegret.IsSubgradientAt")
The scalar $`g` is a subgradient of $`f` at $`x` when
$$`
  f(x)+g(y-x)\le f(y)\qquad\text{for every }y\in\mathbb R.
`
The project uses this elementary supporting-line predicate rather than exposing
Mathlib's set-valued subdifferential API in every theorem.  The elementary
predicate keeps the later supporting-line arguments direct and explicit.
:::

:::definition "uniform_subgradient_bound" (uses := "subgradient_predicate") (lean := "ComparatorAdaptiveNetworkRegret.UniformlyBoundedSubgradients")
A real-valued loss $`f` has uniformly $`G`-bounded subgradients when it is
convex on all of $`\mathbb R`, has at least one supporting slope at every
point, and
$$`
  g\in\partial f(x)\quad\Longrightarrow\quad |g|\le G
`
for every $`x,g\in\mathbb R`.  This is a function-class assumption, not only a
bound on the single oracle response at the played point.  The theorem statements
also assume $`G\ge0` or $`G>0` wherever that fact is needed.
:::

:::definition "online_learning_game" (uses := "uniform_subgradient_bound,network_regret") (lean := "ComparatorAdaptiveNetworkRegret.OnlineLearningGame, ComparatorAdaptiveNetworkRegret.OnlineLearningGame.Play, ComparatorAdaptiveNetworkRegret.OnlineLearningGame.Play.roundRegret, ComparatorAdaptiveNetworkRegret.OnlineLearningGame.Play.regret, ComparatorAdaptiveNetworkRegret.OnlineLearningGame.Play.subgradient_bound")
`OnlineLearningGame` fixes the communication graph and the known positive
bound $`G`. In a round the nodes predict, the adversary selects losses, and
the local oracles return subgradients. A `game.Play Time` records these
outcomes together with global boundedness of every loss and validity of every
oracle response. Thus `play.roundRegret t u` and `play.regret u` refer to the
paper's regret quantities without repeating their defining arrays.

The graph need not be connected in the definition: connectivity is a premise
of constructions such as the universal half correction. Rounds may have any
finite index type for pathwise inequalities; causal algorithms use `Fin T`.
:::

:::lemma_ "bounded_subgradients_imply_lipschitz" (uses := "uniform_subgradient_bound") (lean := "ComparatorAdaptiveNetworkRegret.subgradientBound_implies_lipschitz")
If every subgradient of a finite convex function $`f:\mathbb R\to\mathbb R`
has magnitude at most $`G`, then
$$`
  |f(x)-f(y)|\le G|x-y|
  \qquad (x,y\in\mathbb R).
`
:::

:::proof "bounded_subgradients_imply_lipschitz" (uses := "uniform_subgradient_bound")
Fix $`x,y` and obtain $`g_x\in\partial f(x)` from the explicit existence
field of {bpref "uniform_subgradient_bound"}[the uniform assumption].
The supporting inequality at $`x` gives
$$`
  f(x)-f(y)\le g_x(x-y)\le |g_x|\,|x-y|\le G|x-y|.
`
Repeat at $`y` to bound $`f(y)-f(x)`.  The Lean proof rewrites `abs_le` as
these two inequalities, bounds each signed product by its absolute value,
uses `abs_mul` and `abs_sub_comm`, and applies
`mul_le_mul_of_nonneg_right` to the corresponding uniform slope bound.
Linear arithmetic closes the supporting-line rearrangements; no
differentiability is used.
:::

:::proposition "local_gradient_bound_is_insufficient" (uses := "subgradient_predicate") (lean := "ComparatorAdaptiveNetworkRegret.localGradientCounterexampleLoss, ComparatorAdaptiveNetworkRegret.local_gradient_bound_is_insufficient")
Bounding only the oracle response returned at the played point cannot control
cross-evaluation.  For any $`M>0`, the convex function
$$`
 f_M(x)=\begin{cases}0,&x\le0,\\Mx,&x>0\end{cases}
`
has $`0\in\partial f_M(0)`, while $`f_M(1)-f_M(0)=M`.
:::

:::proof "local_gradient_bound_is_insufficient" (uses := "subgradient_predicate")
Define $`f_M(x)=M\max(x,0)`.  The checked proof expands `ConvexOn` and uses
`max_le`: each coordinate satisfies $`x\le\max(x,0)` and the convex
coefficients are nonnegative, while the zero branch is nonnegative.  Multiplying
this inequality by $`M\ge0` gives convexity.  Unfold
{bpref "subgradient_predicate"}[] at
$`x=0,g=0`; the goal is $`0\le M\max(y,0)`, discharged using $`M>0` and
nonnegativity of `max`.  The value calculation at zero and one is `simp`.
Because $`M` is arbitrary, no constant inferred from the selected slope at zero
can bound the cross difference.
:::

:::lemma_ "network_diagonal_bound" (uses := "online_learning_game,complete_disagreement,bounded_subgradients_imply_lipschitz") (lean := "ComparatorAdaptiveNetworkRegret.network_diagonal_bound")
Cross-evaluation is bounded by diagonal local loss differences plus disagreement:
$$`
 r_t^{\mathrm{net}}(u)
 \le\frac1N\sum_j[\ell_{j,t}(x_{j,t})-\ell_{j,t}(u)]+GD_N(x_t).
`
:::

:::proof "network_diagonal_bound" (uses := "bounded_subgradients_imply_lipschitz")
Insert $`\ell_{j,t}(x_{j,t})` into each pair's loss difference and apply the
Lipschitz bound. Sum over both node indices. The diagonal term is independent
of the first index, contributing a factor $`N`; the other term is exactly
$`GN^2D_N(x_t)`. Divide by $`N^2>0` and cancel.
:::

:::lemma_ "network_linearization" (uses := "online_learning_game,complete_disagreement,subgradient_predicate") (lean := "ComparatorAdaptiveNetworkRegret.network_linearization")
Suppose $`g_{j,t}\in\partial\ell_{j,t}(x_{j,t})` and every local loss has
uniformly $`G`-bounded subgradients.  Then
$$`
 r_t^{\mathrm{net}}(u)
 \le \frac1N\sum_j g_{j,t}(x_{j,t}-u)+G D_N(x_t).
`
:::

:::proof "network_linearization" (uses := "network_diagonal_bound")
Apply {bpref "network_diagonal_bound"}[], then use each selected oracle
subgradient to bound
$`\ell_{j,t}(x_{j,t})-\ell_{j,t}(u)\le g_{j,t}(x_{j,t}-u)`.
Monotonicity of the finite average proves the result.
:::

:::definition "realized_regret_bound" (uses := "finite_average") (lean := "ComparatorAdaptiveNetworkRegret.RealizedRegretBound")
For one finite trace of actions $`a_t`, normalized feedback $`z_t`, and a
realized envelope $`\mathcal R`, the black-box premise is
$$`
  \sum_t z_t(a_t-v)\le\mathcal R(v)
  \qquad\text{for every }v\in\mathbb R.
`
The separate feedback-domain premise is $`|z_t|\le1`.  Packaging only the
realized inequality is intentional: $`\mathcal R` may depend on the complete
feedback history, and the graph proof never reads the learner's internal state.
:::

:::definition "causal_online_linear_learner" (uses := "realized_regret_bound") (lean := "ComparatorAdaptiveNetworkRegret.OnlineLinearLearner, ComparatorAdaptiveNetworkRegret.OnlineLinearLearner.Follows, ComparatorAdaptiveNetworkRegret.OnlineLinearLearner.realizedRegretBound")
An `OnlineLinearLearner` predicts at round $`t` from a history of exactly
$`t` feedback values. Its bound may depend on the completed feedback trace,
and its guarantee holds for every trace with $`|z_t|\le1`.
`learner.Follows action feedback` says that every action is the prediction
from that learner on the preceding feedback. This causal interface produces
the realized inequality consumed by the transfer theorem.
:::

This completes the loss-side part of the reduction.  The next chapter builds a
graph penalty large enough to pay the $`G D_N(x_t)` term in
{bpref "network_linearization"}[the network linearization].
