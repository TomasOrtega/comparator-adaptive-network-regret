import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Correction

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The Edge-Corrected Black-Box Transfer" =>

Fix admissible symmetric weights $`\beta`.  This chapter turns the geometric
domination $`D_N\le\operatorname{TV}_\beta` into bounded local feedback for
arbitrary online linear learners. Corrections are sums over neighboring
prediction differences, exactly as in the manuscript.

:::definition "edge_mass_and_load" (uses := "edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.totalEdgeMass, ComparatorAdaptiveNetworkRegret.incidentLoad")
Define the total undirected mass and node incident load by
$$`
 |\beta|_E=\frac12\sum_{i,j}\beta_{ij},
 \qquad
 \kappa_i=N\sum_j\beta_{ij}.
`
The first half-sum counts every undirected pair once.  The factor $`N` in
$`\kappa_i` is chosen so the correction payment has coefficient exactly $`G`.
:::

:::definition "local_scale" (uses := "edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.localScale, ComparatorAdaptiveNetworkRegret.averageLocalScale")
For a known gradient bound $`G>0`, node $`i` uses
$$`
 \lambda_i=G(1+\kappa_i),
 \qquad
 \bar\lambda_\beta=\frac1N\sum_i\lambda_i.
`
All $`\kappa_i` are nonnegative, hence $`\lambda_i\ge G>0`; this positivity is
the reusable side condition for every later division.
:::

:::lemma_ "average_local_scale" (uses := "local_scale") (lean := "ComparatorAdaptiveNetworkRegret.averageLocalScale_eq_totalEdgeMass")
The average scale has the exact mass formula
$$`
 \bar\lambda_\beta=G\bigl(1+2|\beta|_E\bigr).
`
:::

:::proof "average_local_scale" (uses := "edge_mass_and_load")
Expand the finite average and $`\lambda_i`.  The constant term contributes
$`G`.  For the load term,
$$`
 \frac1N\sum_i G\kappa_i
 =\frac1N\sum_i GN\sum_j\beta_{ij}
 =G\sum_{i,j}\beta_{ij}=2G|\beta|_E.
`
Use `Finset.sum_add_distrib`, `Finset.sum_const`, and `Fintype.card_pos` to
cancel the cast of $`N`.  Unfolding {bpref "edge_mass_and_load"}[] then leaves a
commutative-ring identity.  In the checked proof `simp_rw [mul_add,
Finset.sum_add_distrib, ← Finset.mul_sum]` performs the two sum
normalizations, and `field_simp` uses the nonzero node count.
:::

:::definition "played_action" (uses := "local_scale") (lean := "ComparatorAdaptiveNetworkRegret.playedAction")
If the private learner outputs $`a_i`, the wrapper plays
$$`
  x_i=\frac{a_i}{\lambda_i}.
`
The private state remains opaque.  Only $`a_i` is exchanged with the wrapper,
and only the scaled prediction $`x_i` is sent across active edges.
:::

:::definition "sign_correction" (uses := "edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.signCorrection")
With the convention $`\operatorname{sgn}(0)=0`, define
$$`
 c_i(x)=GN\sum_j\beta_{ij}\operatorname{sgn}(x_i-x_j).
`
For one undirected edge, its contributions at $`i` and $`j` have the same
weight and opposite signs, as in the paper's `sec:reduction`.
:::

:::definition "normalized_augmented_feedback" (uses := "sign_correction,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.augmentedFeedback, ComparatorAdaptiveNetworkRegret.normalizedFeedback")
Given the selected local subgradient $`g_i`, the wrapper forms
$$`
 \widetilde g_i=g_i+c_i(x),
 \qquad z_i=\frac{\widetilde g_i}{\lambda_i}.
`
The next three lemmas are the complete graph-algebra interface used by the
transfer theorem.
:::

:::definition "edge_corrected_play" (uses := "online_learning_game,admissible_edge_weights,local_scale,normalized_augmented_feedback") (lean := "ComparatorAdaptiveNetworkRegret.EdgeCorrection, ComparatorAdaptiveNetworkRegret.EdgeCorrection.scale, ComparatorAdaptiveNetworkRegret.EdgeCorrection.averageScale, ComparatorAdaptiveNetworkRegret.EdgeCorrection.action, ComparatorAdaptiveNetworkRegret.EdgeCorrection.feedback, ComparatorAdaptiveNetworkRegret.EdgeCorrection.HasRegretBounds, ComparatorAdaptiveNetworkRegret.EdgeCorrection.Follows, ComparatorAdaptiveNetworkRegret.EdgeCorrection.playedAction_eq, ComparatorAdaptiveNetworkRegret.EdgeCorrection.feedback_bounded")
An `EdgeCorrection game` bundles admissible weights supported on the game's
graph. Given a play, it defines the private action $`a_{i,t}=\lambda_i x_{i,t}`
and normalized feedback $`z_{i,t}`. The checked identity `playedAction_eq`
recovers $`x_{i,t}=a_{i,t}/\lambda_i`, so this is the same wrapper as the
paper's algorithm.

`correction.HasRegretBounds play bound` records the local learner guarantees
on these actions and feedback. `correction.Follows play learner` additionally
specifies causal learners. The global loss bound implies unit feedback through
`correction.feedback_bounded`.
:::

:::lemma_ "correction_zero_sum" (uses := "sign_correction") (lean := "ComparatorAdaptiveNetworkRegret.signCorrection_sum_eq_zero")
For every profile,
$$`
  \sum_i c_i(x)=0.
`
:::

:::proof "correction_zero_sum"
Expand the ordered double sum.  Average it with the same sum after swapping
$`i` and $`j`.  Symmetry gives $`\beta_{ji}=\beta_{ij}` and
$`\operatorname{sgn}(x_j-x_i)=-\operatorname{sgn}(x_i-x_j)`, so every paired
summand vanishes.  The Lean proof names the double sum `S`, proves `S = -S`
by `Finset.sum_comm`, two `Finset.sum_congr` steps, symmetry, and
`Real.sign_neg`, and concludes `S=0` by `linarith`.  The scalar prefactor then
simplifies to zero.
:::

:::lemma_ "correction_payment" (uses := "weighted_graph_tv") (lean := "ComparatorAdaptiveNetworkRegret.signCorrection_payment")
For every common comparator $`u`, the correction pays exactly the graph TV:
$$`
 \frac1N\sum_i c_i(x)(x_i-u)
 =G\operatorname{TV}_\beta(x).
`
:::

:::proof "correction_payment" (uses := "weighted_graph_tv")
Pair endpoint contributions against the profile $`y_i=x_i-u`:
$$`
 \frac1N\sum_i c_i(x)y_i
 =\frac G2\sum_{i,j}\beta_{ij}\operatorname{sgn}(x_i-x_j)(y_i-y_j).
`
The common comparator cancels inside $`y_i-y_j=x_i-x_j`. Use
$`\operatorname{sgn}(d)d=|d|` to obtain the half double sum defining
$`G\operatorname{TV}_\beta(x)`. The checked helper `signCorrection_pairing`
proves this endpoint identity for arbitrary profiles $`y` by symmetry and
`Real.sign_neg`, then cancels $`N>0` in the finite average.
:::

:::lemma_ "correction_local_bound" (uses := "sign_correction,edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.abs_signCorrection_le")
Each coordinate obeys
$$`
  |c_i(x)|\le G\kappa_i.
`
:::

:::proof "correction_local_bound"
Use the finite triangle inequality and $`|\operatorname{sgn} r|\le1`:
$$`
 |c_i|
 \le GN\sum_j|\beta_{ij}\operatorname{sgn}(x_i-x_j)|
 \le GN\sum_j\beta_{ij}=G\kappa_i.
`
The absolute value of the nonnegative prefactor $`GN` simplifies using
$`G\ge0` and $`N\ge0`.  Apply `Finset.abs_sum_le_sum_abs`, rewrite
`abs_mul`, and use `EdgeWeights.nonnegative` to replace $`|\beta_{ij}|` by
$`\beta_{ij}`.
:::

:::corollary "normalized_feedback_bounded" (uses := "normalized_augmented_feedback") (lean := "ComparatorAdaptiveNetworkRegret.abs_normalizedFeedback_le_one")
If $`|g_i|\le G` and $`G>0`, then
$$`
  |z_i|\le1.
`
:::

:::proof "normalized_feedback_bounded" (uses := "correction_local_bound")
The triangle inequality and {bpref "correction_local_bound"}[] give
$`|g_i+c_i|\le G+G\kappa_i=\lambda_i`.  Prove
$`0<\lambda_i` from $`G>0` and $`\kappa_i\ge0`.  Rewrite
$`|z_i|=|g_i+c_i|/\lambda_i` with `abs_div` and `abs_of_pos`, then apply
`div_le_one`.  This proof is coordinatewise and uses no network-wide maximum.
:::

:::definition "penalized_loss" (uses := "weighted_graph_tv,finite_average") (lean := "ComparatorAdaptiveNetworkRegret.penalizedLoss, ComparatorAdaptiveNetworkRegret.penalizedLoss_consensus")
As in the proof of the paper's main theorem, define
$$`
 F_t^{\mathrm{reg}}(x)=\frac1N\sum_i\ell_{i,t}(x_i)+G\operatorname{TV}_\beta(x).
`
On the consensus profile $`u\mathbf1`, the TV term vanishes, so
$`F_t^{\mathrm{reg}}(u\mathbf1)=N^{-1}\sum_i\ell_{i,t}(u)`.
:::

:::lemma_ "penalized_loss_subgradient" (uses := "penalized_loss,sign_correction,subgradient_predicate") (lean := "ComparatorAdaptiveNetworkRegret.signCorrection_pairing, ComparatorAdaptiveNetworkRegret.signCorrection_le_weightedTV, ComparatorAdaptiveNetworkRegret.penalizedLoss_subgradient")
The augmented feedback is a supporting vector for the penalized loss:
$$`
 F_t^{\mathrm{reg}}(x)+\frac1N\sum_i\widetilde g_i(x)(y_i-x_i)\le F_t^{\mathrm{reg}}(y)
 \qquad\text{for every profile }y.
`
Thus $`\widetilde g(x)/N` is a subgradient of $`F_t^{\mathrm{reg}}` at $`x`.
:::

:::proof "penalized_loss_subgradient" (uses := "correction_payment")
Pair the endpoint terms against the arbitrary profile $`y`:
$$`
 \frac1N\sum_i c_i(x)y_i
 =\frac G2\sum_{i,j}\beta_{ij}\operatorname{sgn}(x_i-x_j)(y_i-y_j)
 \le G\operatorname{TV}_\beta(y).
`
The inequality uses $`\operatorname{sgn}(a)b\le|b|`. Subtract the exact payment
$`N^{-1}\sum_i c_i(x)x_i=G\operatorname{TV}_\beta(x)` to get the TV
supporting inequality. Add the average of the local loss supporting inequalities
and combine the two feedback terms.
:::

:::lemma_ "penalized_loss_reduction" (uses := "penalized_loss,cut_characterization,correction_payment") (lean := "ComparatorAdaptiveNetworkRegret.network_le_penalizedLoss, ComparatorAdaptiveNetworkRegret.penalizedLoss_le_augmentedFeedback")
For admissible weights and every common comparator $`u`,
$$`
 r_t^{\mathrm{net}}(u)
 \le F_t^{\mathrm{reg}}(x_t)-F_t^{\mathrm{reg}}(u\mathbf1)
 \le\frac1N\sum_i\widetilde g_{i,t}(x_{i,t}-u).
`
:::

:::proof "penalized_loss_reduction" (uses := "network_diagonal_bound,penalized_loss_subgradient")
The Lipschitz bound separates the cross-evaluations from diagonal local losses
with cost $`GD_N(x_t)`. Cut domination replaces this cost by
$`G\operatorname{TV}_\beta(x_t)`, giving the first inequality. For the second, specialize
{bpref "penalized_loss_subgradient"}[] to the consensus profile $`u\mathbf1`
and rearrange the supporting inequality.
:::

:::proposition "one_round_reduction" (uses := "played_action") (lean := "ComparatorAdaptiveNetworkRegret.oneRoundNetworkToLinearReduction")
For admissible $`\beta`, valid local subgradients, and every comparator $`u`,
$$`
 r_t^{\mathrm{net}}(u)
 \le\frac1N\sum_i\widetilde g_{i,t}(x_{i,t}-u).
`
:::

:::proof "one_round_reduction" (uses := "penalized_loss_reduction")
Compose the two inequalities in {bpref "penalized_loss_reduction"}[]. No learner
property is used at this stage.
:::

:::lemma_ "normalization_identity" (uses := "normalized_augmented_feedback,played_action") (lean := "ComparatorAdaptiveNetworkRegret.normalizedFeedback_identity")
The augmented linear term rewrites as
$$`
 \frac1N\sum_i\widetilde g_i(x_i-u)
 =\frac1N\sum_i z_i(a_i-\lambda_i u).
`
:::

:::proof "normalization_identity" (uses := "one_round_reduction")
Work pointwise in $`i`.  Substitute
$`x_i=a_i/\lambda_i` and $`z_i=\widetilde g_i/\lambda_i`.  Since
$`\lambda_i>0`, `field_simp` (or `div_mul_eq_mul_div` followed by cancellation)
shows
$$`
 \widetilde g_i(a_i/\lambda_i-u)
 =(\widetilde g_i/\lambda_i)(a_i-\lambda_i u).
`
Apply congruence under the finite average.  Keeping this identity separate
prevents field normalization from obscuring the order argument in
{bpref "one_round_reduction"}[].
:::

:::theorem "black_box_transfer" (uses := "edge_corrected_play,realized_regret_bound") (lean := "ComparatorAdaptiveNetworkRegret.blackBoxNodewiseTransfer")
Let each node's realized base-learner certificate be
$`\mathcal R_i`.  For any finite horizon and common comparator $`u`,
$$`
 R_T^{\mathrm{net}}(u)
 \le\frac1N\sum_i\mathcal R_i(\lambda_i u).
`
The result is pathwise and permits heterogeneous learners and
history-dependent realized envelopes.
:::

:::proof "black_box_transfer" (uses := "one_round_reduction,normalization_identity,realized_regret_bound")
Apply {bpref "one_round_reduction"}[] at every $`t` and sum with
`Finset.sum_le_sum`.  Rewrite each round by
{bpref "normalization_identity"}[], then commute the finite time and node sums:
$$`
 R_T^{\mathrm{net}}(u)
 \le\frac1N\sum_i\sum_{t<T}
 z_{i,t}(a_{i,t}-\lambda_i u).
`
For fixed $`i`, instantiate {bpref "realized_regret_bound"}[the base guarantee]
at the scalar comparator $`v=\lambda_i u`.  Apply `Finset.sum_le_sum` over
nodes and fold the finite average.  The normalized-feedback bound establishes
that each learner call is legal, but the regret hypothesis already records the
only property of the learner used in this algebra.
:::

:::corollary "causal_learner_transfer" (uses := "black_box_transfer,causal_online_linear_learner,edge_corrected_play") (lean := "ComparatorAdaptiveNetworkRegret.onlineLearnerTransfer")
If the corrected play follows causal learners, its network regret is bounded
by their average realized bounds at $`\lambda_i u`. The Lean theorem checks
their unit-feedback premises using `feedback_bounded` and applies
{bpref "black_box_transfer"}[].
:::

:::corollary "universal_half_transfer" (uses := "ordinary_graph_tv") (lean := "ComparatorAdaptiveNetworkRegret.EdgeCorrection.universalHalf, ComparatorAdaptiveNetworkRegret.universalHalfTransfer")
On any connected graph, specialize to weight $`1/2` on every communication
edge.  Then
$$`
 R_T^{\mathrm{net}}(u)
 \le\frac1N\sum_i
 \mathcal R_i\!\left(\lambda_i(\beta^{1/2})u\right).
`
This wrapper requires no route counts or cut optimization.  The topology
chapter separately proves the exact rewrite
$`\lambda_i(\beta^{1/2})=G(1+Nd_i/2)`.
:::

:::proof "universal_half_transfer" (uses := "black_box_transfer,universal_half_tv,ordinary_graph_tv")
Use the half-edge instance from {bpref "ordinary_graph_tv"}[].  The proof first
shows `SupportedOn graph` directly: a positive half-edge coefficient cannot
come from a nonedge.  It then obtains admissibility from the reverse direction
of {bpref "cut_characterization"}[], rewriting weighted TV with
`weightedTV_halfGraphWeights` and applying
{bpref "universal_half_tv"}[].  These two fields are passed unchanged to
{bpref "black_box_transfer"}[]; no node-cardinality split or repeated
one-round argument is needed.
:::

:::proposition "two_node_half_correction" (uses := "sign_correction,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.twoNode_halfCorrection_specialization")
On the complete graph with two nodes, write $`s=\operatorname{sgn}(x_0-x_1)`.
The universal half-edge correction and scales are exactly
$$`
 c(x)=G(s,-s),
 \qquad \lambda_0=\lambda_1=2G.
`
Moreover, for every common comparator $`u`,
$$`
 \frac12\sum_{i=0}^1 c_i(x)(x_i-u)=G D_2(x).
`
Thus the two correction coordinates cancel at the comparator and pay the
complete two-node disagreement with equality.
:::

:::proof "two_node_half_correction" (uses := "correction_zero_sum,correction_payment,ordinary_graph_tv,two_node_half_tv_equality")
Enumerate the two indices with `fin_cases`.  In the correction sum, the
diagonal term vanishes and the other coefficient is $`1/2`; the prefactor
$`GN=2G` leaves $`G\operatorname{sgn}(x_0-x_1)`.  For node one, rewrite
$`x_1-x_0=-(x_0-x_1)` and use `Real.sign_neg`.  The same enumeration gives
$`\sum_j\beta_{ij}=1/2`, hence $`\kappa_i=1` and $`\lambda_i=2G`.
For the payment, the checked proof specializes
{bpref "correction_payment"}[] and rewrites half-edge TV with
{bpref "ordinary_graph_tv"}[the half-weighted-TV bridge], followed by
{bpref "two_node_half_tv_equality"}[the exact $`K_2` identity].  The latter
also removes the comparator term through {bpref "correction_zero_sum"}[zero
sum].  `norm_num [average, nodeCount]` closes the remaining cardinal factors.
:::

:::corollary "common_base_envelope" (uses := "network_regret,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.commonBaseEnvelope")
If every realized local bound is at most one envelope $`\mathcal B`, then
$$`
 R_T^{\mathrm{net}}(u)
 \le\frac1N\sum_i\mathcal B(\lambda_i u).
`
:::

:::proof "common_base_envelope" (uses := "black_box_transfer")
Specialize {bpref "black_box_transfer"}[] to the given nodewise realized
bounds.  For each node $`i`, apply
$`\mathcal R_i(\lambda_i u)\le\mathcal B(\lambda_i u)`.  Monotonicity of the
finite sum (`Finset.sum_le_sum`) preserves these inequalities, and multiplication
by the nonnegative factor $`1/N` preserves the resulting bound.  Nonemptiness
of the node type supplies $`0<(N:\mathbb R)` for this final order step.
:::

:::definition "sublinear_upper_growth" (lean := "ComparatorAdaptiveNetworkRegret.HasSublinearUpperGrowth")
For a real sequence $`a_T`, write $`a_T=o_+(T)` when
$$`
 \forall\epsilon>0\;\exists T_0\;\forall T\ge T_0,
 \qquad a_T\le\epsilon T.
`
This is the one-sided notion appropriate for regret upper bounds.  It avoids
the unjustified stronger assertion $`R_T/T\to0`, since realized regret may be
negative even when its upper envelope is $`o(T)`.
:::

:::corollary "common_envelope_sublinear_regret" (uses := "black_box_transfer,sublinear_upper_growth") (lean := "ComparatorAdaptiveNetworkRegret.nodewiseEnvelope_sublinearNetworkRegret, ComparatorAdaptiveNetworkRegret.commonEnvelope_sublinearNetworkRegret")
Let $`\mathcal R_{i,T}(v)` be nodewise horizon-indexed envelopes. If
$`\mathcal R_{i,T}(v)=o_+(T)` for every fixed $`i,v` and
$$`
 R_T^{\mathrm{net}}(u)
 \le \frac1N\sum_i\mathcal R_{i,T}(\lambda_i u)
`
at every horizon, then $`R_T^{\mathrm{net}}(u)=o_+(T)` for every fixed
comparator $`u`.
:::

:::proof "common_envelope_sublinear_regret" (uses := "black_box_transfer")
Fix $`u` and $`\epsilon>0`.  For each node $`i`, apply pointwise
sublinearity to the single, horizon-independent value $`\lambda_i u`, with
tolerance $`\epsilon`, obtaining a threshold $`T_i`.  Because the node type
is finite, the checked proof takes $`T_0=\sum_iT_i`.  Each $`T_i\le T_0` by
`Finset.single_le_sum`, so for $`T\ge T_0` every summand satisfies
$`\mathcal R_{i,T}(\lambda_i u)\le\epsilon T`.  Apply `Finset.sum_le_sum`, divide
by $`N>0`, and simplify the average of the constant function to
$`\epsilon T`. Compose this bound with
{bpref "black_box_transfer"}[the horizonwise transfer inequality]. A common envelope is the special case independent of $`i`.
:::

:::lemma_ "exact_penalty_identity" (uses := "normalized_augmented_feedback") (lean := "ComparatorAdaptiveNetworkRegret.exactPenaltyIdentity")
At comparator zero, the augmented product-space linear loss is
$$`
 \frac1N\sum_i\widetilde g_i x_i
 =\frac1N\sum_i g_i x_i+G\operatorname{TV}_\beta(x).
`
The penalty vanishes on every consensus profile, which is why it changes the
online dynamics without altering the common-comparator term.
:::

:::proof "exact_penalty_identity" (uses := "correction_payment")
Expand $`\widetilde g_i=g_i+c_i`, distribute the finite average, and apply
{bpref "correction_payment"}[] with $`u=0`.  Simplify $`x_i-0`.  The identity is
exact; no admissibility assumption is needed.
:::

The following supplementary extension keeps the same fixed comparator scales
while allowing the correction weights to change. It is not needed for the
paper's fixed-weight algorithm.

:::theorem "time_varying_fixed_scale_transfer" (lean := "ComparatorAdaptiveNetworkRegret.TimeVaryingCorrection, ComparatorAdaptiveNetworkRegret.TimeVaryingCorrection.HasRegretBounds, ComparatorAdaptiveNetworkRegret.TimeVaryingCorrection.feedback_bounded, ComparatorAdaptiveNetworkRegret.fixedScaleTimeVaryingWeightsTransfer")
The correction weights may vary with $`t` if each $`\beta_t` is admissible and
one fixed envelope $`\bar\beta` satisfies
$$`
 \kappa_i(\beta_t)\le\kappa_i(\bar\beta)
 \qquad\text{for all }i,t.
`
The wrapper then normalizes every round with the fixed scale
$`G(1+\kappa_i(\bar\beta))`, and the same nodewise transfer bound holds.
:::

:::proof "time_varying_fixed_scale_transfer" (uses := "black_box_transfer,normalized_feedback_bounded,one_round_reduction,correction_local_bound")
At round $`t`, repeat {bpref "one_round_reduction"}[] with $`\beta_t` to pay the
current disagreement.  The load domination replaces
{bpref "correction_local_bound"}[] by
$`|c_{i,t}|\le G\kappa_i(\bar\beta)`, so normalization by the fixed scale
still gives $`|z_{i,t}|\le1`.  Because the scale does not depend on $`t`, the
base comparator remains the single value $`\lambda_i u`; now sum and invoke
the realized regret bound exactly as in {bpref "black_box_transfer"}[].  Allowing
the normalization itself to vary would instead create a moving comparator and
is not covered by this statement.
:::
