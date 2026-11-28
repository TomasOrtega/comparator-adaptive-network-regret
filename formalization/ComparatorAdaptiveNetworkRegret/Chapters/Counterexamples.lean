import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Counterexamples

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Counterexamples to Uncorrected and State-Averaged KT" =>

This chapter formalizes the two negative results in the paper.  Both use two
scalar KT learners and the comparator zero.  Their losses are *oblivious after
precomputation*: every kink is defined from a closed-form state trajectory,
and a separate theorem proves that the recursive algorithm follows that
trajectory.  Thus none of the formal statements relies on choosing a loss by
inspecting an opaque run-time action.

We suppress the fixed endowment argument for simplicity.

Both proofs use the loss prescription in `cex:two-node-kink`. Each learner
has its own precomputed low predictions, which determine the kink locations.

Rounds are one-based in this chapter.  A prediction at round $`t` uses the
state after $`t-1` updates, and every state-domain statement consequently
assumes $`1\le t`.  All asymptotic statements are sequences on $`\mathbb N`
with filter `atTop`; a neighborhood $`\mathcal N(a)` is Mathlib's `nhds a`.

:::definition "counterexample_coordinates" (lean := "ComparatorAdaptiveNetworkRegret.CounterexampleNode, ComparatorAdaptiveNetworkRegret.highNode, ComparatorAdaptiveNetworkRegret.lowNode, ComparatorAdaptiveNetworkRegret.twoNodeProfile, ComparatorAdaptiveNetworkRegret.twoNodeMean, ComparatorAdaptiveNetworkRegret.twoNodeDisagreement")
The node type is $`\operatorname{Fin}2`, with coordinates $`H=0` and $`L=1`.
For a profile $`S=(S_H,S_L)`, define
$$`
 m(S)=\frac{S_H+S_L}{2},
 \qquad
 d(S)=\frac{S_H-S_L}{2}.
`
Conversely, `twoNodeProfile high low` is the function with these two
coordinates.  The elementary inverse identities are
$`S_H=m(S)+d(S)` and $`S_L=m(S)-d(S)`; they are the bridge from the scalar
gossip recurrences back to equality of profiles.
:::

:::definition "counterexample_losses" (uses := "subgradient_predicate,uniform_subgradient_bound") (lean := "ComparatorAdaptiveNetworkRegret.affineLoss, ComparatorAdaptiveNetworkRegret.kinkLoss")
For a slope $`q`, the affine primitive is $`A_q(x)=qx`.  For
$`q_-\le q_+` and kink $`a`, the continuous piecewise-affine primitive is
$$`
 K_{q_-,q_+,a}(x)=
 \begin{cases}
 q_-x,&x\le a,\\
 q_-a+q_+(x-a),&a<x.
 \end{cases}
`
Its value is continuous at $`a`, and its one-sided slopes increase from
$`q_-` to $`q_+`.
:::

:::lemma_ "counterexample_loss_validity" (uses := "counterexample_losses") (lean := "ComparatorAdaptiveNetworkRegret.affineLoss_uniformlyBoundedSubgradients, ComparatorAdaptiveNetworkRegret.kinkLoss_uniformlyBoundedSubgradients, ComparatorAdaptiveNetworkRegret.kinkLoss_leftSlope_subgradient")
If $`|q|\le G`, then $`A_q` is convex and every supporting slope has
magnitude at most $`G`.  If
$$`
 q_-\le q_+,
 \qquad |q_-|\le G,
 \qquad |q_+|\le G,
`
then the same conclusion holds for $`K_{q_-,q_+,a}`.  Moreover,
$`q_-\in\partial K_{q_-,q_+,a}(a)`.
:::

:::proof "counterexample_loss_validity"
For the affine function, unfold the supporting-line predicate.  Applying it
once with $`y=x+1` and once with $`y=x-1` shows that any supporting slope is
exactly $`q`.  Prove convexity directly from `ConvexOn`: introduce the two
points and convex coefficients, unfold `affineLoss`, and close the resulting
equality with `ring`.
For the kink, define the two affine functions
$`q_-x` and $`q_+x+(q_--q_+)a`.  Their pointwise maximum is convex by
`ConvexOn.sup`; splitting on $`x\le a` shows that it is exactly
$`K_{q_-,q_+,a}`.  To bound an arbitrary supporting slope $`g` at $`x`, apply
its supporting inequality at $`x-1` and $`x+1`.  Unfolding the two branches
and `linarith` give $`q_-\le g\le q_+`, independently of which branch contains
$`x`.  Combine these endpoint inequalities with the two absolute-value
hypotheses via `abs_le`.  Finally, to show that $`q_-` supports at $`a`, split
the arbitrary test point $`y` at $`y\le a`; the right-hand case is exactly the
slope-order inequality multiplied by $`0<y-a`.
:::

:::definition "local_regret_benchmark" (uses := "counterexample_coordinates") (lean := "ComparatorAdaptiveNetworkRegret.localRoundRegret")
For comparison with cross-evaluated network regret, the average own-node
benchmark is
$$`
 r_t^{\mathrm{loc}}(u)
 =\frac12\sum_{i\in\{H,L\}}
   \bigl(\ell_{i,t}(x_{i,t})-\ell_{i,t}(u)\bigr).
`
It omits the two off-diagonal loss evaluations and is therefore a genuinely
different quantity.
:::

:::definition "two_node_kink_construction" (uses := "counterexample_losses,counterexample_coordinates") (lean := "ComparatorAdaptiveNetworkRegret.independentGradient, ComparatorAdaptiveNetworkRegret.independentHighLoss, ComparatorAdaptiveNetworkRegret.twoNodeKinkLowLoss")
At every round prescribe
$$`
 g_H=-\frac{17}{18},
 \qquad g_L=-\frac1{18}.
`
The high loss is affine with slope $`-17/18`. The low loss is affine with
slope $`-1/18` in round one, then uses the kink $`K_{-1/18,1,x_{L,t}}`.
:::

The first construction runs the two KT copies independently.

:::definition "independent_closed_trace" (uses := "two_node_kink_construction,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.independentHighState, ComparatorAdaptiveNetworkRegret.independentLowState, ComparatorAdaptiveNetworkRegret.independentState, ComparatorAdaptiveNetworkRegret.independentHighPrediction, ComparatorAdaptiveNetworkRegret.independentLowPrediction, ComparatorAdaptiveNetworkRegret.independentPrediction")
Immediately before the one-based round $`t`, the intended states and KT
predictions are
$$`
 S_{H,t-1}=\frac{17}{18}(t-1),
 \qquad
 S_{L,t-1}=\frac1{18}(t-1),
 \qquad
 x_{i,t}=h_t^{\mathrm{KT}}(S_{i,t-1}).
`
The endowment $`\varepsilon` is a parameter of the predictions, but not of
the prescribed feedback or state trajectory.
:::

:::definition "independent_precomputed_losses" (uses := "two_node_kink_construction,independent_closed_trace") (lean := "ComparatorAdaptiveNetworkRegret.independentLowLoss, ComparatorAdaptiveNetworkRegret.independentLoss")
Use {bpref "two_node_kink_construction"}[the two-node kink construction].
Because $`x_{L,t}` is the explicit function of $`t` in
{bpref "independent_closed_trace"}[], the complete loss sequence is fixed once
$`\varepsilon` is fixed.
:::

:::lemma_ "independent_state_recurrence" (uses := "independent_closed_trace,kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.independent_states_follow_updates")
For every $`t\ge1`, the displayed states are exactly the KT accumulated
feedback states:
$$`
 S_{H,t-1}=\operatorname{ktState}((-17/18)_{k\ge0},t-1).
`
$$`
 S_{L,t-1}=\operatorname{ktState}((-1/18)_{k\ge0},t-1).
`
:::

:::proof "independent_state_recurrence"
Unfold `ktState`; its outer minus sign changes the two constant negative
feedbacks into positive sums.  Rewrite a sum over `Finset.range (t-1)` of a
constant with `Finset.sum_const` and `Finset.card_range`, then normalize the
natural cast.  The assumption $`1\le t` permits `Nat.cast_sub` and turns
`((t - 1 : Nat) : Real)` into $`t-1`.  Both coordinates then close by `ring`.
:::

:::proposition "independent_actual_KT_trace" (uses := "independent_closed_trace,kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.independentPrediction_eq_ktAction, ComparatorAdaptiveNetworkRegret.independent_predictions_form_KTTraces")
For every node $`i` and one-based round $`t\ge1`, the closed-form prediction
is the action of the actual zero-based KT recursion driven by that node's
constant feedback:
$$`
 x_{i,t}
 =\operatorname{ktAction}
   \bigl(\varepsilon,(k\mapsto g_i),t-1\bigr).
`
Equivalently, fix a horizon $`T` and define, for $`k:\operatorname{Fin}T`,
$$`
 a_i(k)=x_{i,k+1},
 \qquad z_i(k)=g_i.
`
Then `IsKTTrace ε aᵢ zᵢ` holds for each node.  This finite-horizon
statement uses `extendFinFeedback`; its arbitrary zero tail is invisible to
the action at $`k` because that action reads only feedback indices below
$`k`.
:::

:::proof "independent_actual_KT_trace" (uses := "independent_state_recurrence")
For the pointwise identity, unfold `independentPrediction`,
`independentGradient`, `ktAction`, and `ktState`, then use `fin_cases i`.
In the high coordinate, rewrite the state with the first conjunct of
{bpref "independent_state_recurrence"}[]; in the low coordinate, use the
second conjunct.  The only index arithmetic left is
`Nat.sub_add_cancel ht`, which changes $`(t-1)+1` to $`t`.
For the finite trace, introduce $`i` and $`k:\operatorname{Fin}T` and unfold
`IsKTTrace`.  Apply the pointwise identity at $`t=k+1`.  It remains to compare
the infinite constant feedback with `extendFinFeedback zᵢ`.  Prove equality
of their `ktState` sums with `Finset.sum_congr`: if $`j\in\operatorname{range}k`,
then $`j<k<T`, so the dependent `if` in `extendFinFeedback` selects $`z_i(j)`.
After this state rewrite, both `ktAction` expressions are definitionally
equal.  The case $`T=0` is vacuous because there is no $`k:\operatorname{Fin}0`.
:::

:::lemma_ "kt_prediction_positive_monotonicity" (uses := "kt_domains,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPrediction_strictMonoOn_nonnegative")
For $`t\ge1` and $`\varepsilon>0`, the map
$`s\mapsto h_t^{\mathrm{KT}}(s)` is strictly increasing on
$`[0,t-1]`.
:::

:::proof "kt_prediction_positive_monotonicity"
On the prediction domain all Gamma arguments and the denominator in
`ktPotential` are positive by `Real.Gamma_pos_of_pos`.  The potential
$`F_{t-1}^{\mathrm{KT}}` is even by swapping its two Gamma factors.  Apply
the already checked convexity theorem `ktPotential_convexOn`.  For $`0<x<y`,
its `slope_mono_adjacent` inequality at $`-x<x<y`, together with evenness at
$`\pm x`, shows $`F_{t-1}^{\mathrm{KT}}(x)\le F_{t-1}^{\mathrm{KT}}(y)`; the case $`x=0` is the midpoint
inequality for $`-y,y`.  Thus the potential is nondecreasing on
$`[0,t-1]`.
For $`0\le s<s'\le t-1`, positivity and nondecreasingness give
$$`
 sF_{t-1}^{\mathrm{KT}}(s)
 <s'F_{t-1}^{\mathrm{KT}}(s').
`
Divide by the positive real cast of $`t`, unfold `ktPrediction`, and finish
with `div_lt_div_iff_of_pos_right`.  This proof uses Gamma log-convexity from
`Gamma.BohrMollerup` and avoids a digamma monotonicity theorem absent from the
pinned Mathlib.
:::

:::lemma_ "independent_domain_and_order" (uses := "independent_closed_trace,kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.independent_states_mem_predictionDomain, ComparatorAdaptiveNetworkRegret.independent_prediction_order")
For $`t\ge1`, both states lie in the round-$`t` prediction domain
$`[-(t-1),t-1]`.  If also $`\varepsilon>0` and $`t\ge2`, then
$$`
 0<x_{L,t}<x_{H,t}.
`
:::

:::proof "independent_domain_and_order" (uses := "kt_prediction_positive_monotonicity")
For domain membership, unfold the two states and `ktPredictionDomain`.
Because $`0\le1/18\le17/18\le1`, both goals follow from
$`|c(t-1)|=c(t-1)\le t-1`; normalize casts before `nlinarith`.
For ordering, $`t\ge2` makes the cast of $`t-1` strictly positive, so the
explicit coefficients give $`0<S_{L,t-1}<S_{H,t-1}` by `positivity` and
`nlinarith`.  Convert the absolute domain bounds into membership of both
states in $`[0,t-1]`.  Apply
{bpref "kt_prediction_positive_monotonicity"}[strict KT monotonicity] first to
$`0<S_{L,t-1}` and then to $`S_{L,t-1}<S_{H,t-1}`.  Unfolding `ktPrediction`
shows that its value at state zero is zero, giving positivity of the low
prediction.
:::

:::proposition "independent_oracle_validity" (uses := "independent_precomputed_losses") (lean := "ComparatorAdaptiveNetworkRegret.independent_losses_uniformlyBounded, ComparatorAdaptiveNetworkRegret.independent_gradient_isSubgradient, ComparatorAdaptiveNetworkRegret.independent_loss_zero")
For every node, endowment, and round, the precomputed independent loss is
convex with globally unit-bounded subgradients, and the prescribed feedback is
a supporting slope at the prescribed prediction.  For $`\varepsilon>0` and
$`t\ge1`, both losses also vanish at the comparator zero.
:::

:::proof "independent_oracle_validity" (uses := "counterexample_loss_validity,independent_domain_and_order")
Use `fin_cases i`.  At $`H`, apply the affine part of
{bpref "counterexample_loss_validity"}[] and prove $`17/18\le1` by `norm_num`.
At $`L`, apply the affine result in round one and the kink result in
later rounds. The prescribed gradient is the left slope at the kink.
For the zero-value claim, the affine losses vanish at zero. In later
rounds, the nonnegative low prediction from
{bpref "independent_domain_and_order"}[] puts zero on the left branch.
:::

:::lemma_ "independent_exact_regret" (uses := "network_regret") (lean := "ComparatorAdaptiveNetworkRegret.independent_networkRoundRegret_eq, ComparatorAdaptiveNetworkRegret.independent_networkRoundRegret_one")
The first round has zero network regret.  On every round $`t\ge2`, direct
cross-evaluation gives
$$`
 r_t^{\mathrm{net}}(0)
 =\frac{x_{H,t}-37x_{L,t}}{72}.
`
:::

:::proof "independent_exact_regret" (uses := "independent_oracle_validity,independent_domain_and_order")
Expand `networkRoundRegret` and rewrite both `Fin 2` sums with
`Fin.sum_univ_two`.  The high loss is affine at both predictions.  For the low
loss, $`x_{L,t}` is its kink and
$`x_{H,t}>x_{L,t}` selects the right branch.  Rewrite the comparator values
and the four loss evaluations with `simp`, then close the coefficient identity
with `ring`.  At $`t=1`, `norm_num` unfolds both
zero states, both predictions and losses, and simplifies the factor $`s/t` in
`ktPrediction` to zero.
:::

:::definition "independent_cumulative_regret" (uses := "independent_exact_regret") (lean := "ComparatorAdaptiveNetworkRegret.independentNetworkRegret")
The finite-horizon quantity used below is exactly the sum over one-based
rounds:
$$`
 R_T^{\mathrm{ind}}(\varepsilon)
 =\sum_{k<T}r_{k+1}^{\mathrm{net}}(0).
`
:::

:::lemma_ "independent_cumulative_regret_bridge" (uses := "network_regret,independent_cumulative_regret") (lean := "ComparatorAdaptiveNetworkRegret.independentNetworkRegret_eq_networkRegret")
The custom range-indexed notation is exactly the generic regret from the
foundational API on round type $`\operatorname{Fin}T`:
$$`
 R_T^{\mathrm{ind}}(\varepsilon)
 =\operatorname{networkRegret}
   \bigl((k\mapsto\ell^{\mathrm{ind}}_{k+1}),
         (k\mapsto x^{\mathrm{ind}}_{k+1}),0\bigr).
`
The equality holds for every $`T`, including $`T=0`.
:::

:::proof "independent_cumulative_regret_bridge"
Unfold `independentNetworkRegret` and `networkRegret`, reverse the equality,
and apply `Fin.sum_univ_eq_sum_range`.  Its term at natural index $`k<T` is
definitionally
`networkRoundRegret (independentLoss ε (k + 1))
  (independentPrediction ε (k + 1)) 0`,
so the library theorem closes the goal without a summand-level rewrite.  No positivity or
nonempty-horizon assumption is required.
:::

The remaining arguments are analytic.  The Lean declarations express all remainders and
limits using Mathlib filters so that “exponential up to polynomial factors”
never appears as an unquantified assertion.

:::lemma_ "real_gamma_stirling_kernel" (lean := "ComparatorAdaptiveNetworkRegret.logGamma_stirling_remainder_tendsto")
For every sequence $`x_t\to+\infty`, the full real-Gamma Stirling remainder
vanishes:
$$`
 \log\Gamma(x_t)-
 \left((x_t-\tfrac12)\log x_t-x_t+
       \tfrac12\log(2\pi)\right)\longrightarrow0.
`
This is the project-local analytic kernel needed below.  The pinned Mathlib
contains `Real.Gamma`, `Real.Gamma_pos_of_pos`,
`Real.convexOn_log_Gamma`, `Real.Gamma_nat_eq_factorial`, and
`Stirling.tendsto_stirlingSeq_sqrt_pi`, but no theorem packaging this
real-variable asymptotic.
:::

:::proof "real_gamma_stirling_kernel"
Write $`R(x)` for the displayed remainder.  At positive integers, unfold
`Stirling.stirlingSeq` and use `Real.Gamma_nat_eq_factorial` to obtain the
exact identity
$$`
 R(n)=\log(\operatorname{stirlingSeq}(n))-\tfrac12\log\pi.
`
The library limit `Stirling.tendsto_stirlingSeq_sqrt_pi`, continuity of
`Real.log` at $`\sqrt\pi`, and `Real.log_sqrt` then give $`R(n)\to0`.

For a general $`x`, set $`n=\lfloor x\rfloor_{\mathbb N}` and
$`d=x-n`.  On the eventual set $`3\le x` (hence $`3\le n`), Mathlib's floor inequalities give
$`0\le d<1`.  The Bohr--Mollerup interpolation lemmas
`Real.BohrMollerup.f_add_nat_le` and `f_add_nat_ge`, applied to
`Real.convexOn_log_Gamma` and the Gamma recurrence, sandwich the interpolation
slope between $`\log(n-1)` and $`\log n`.  The inequalities
`Real.log_le_sub_one_of_pos` and `Real.one_sub_inv_le_log_of_pos` give the
explicit bounds
$$`
 R(n)-\left(\frac1n+\frac1{n-1}\right)\le R(x)
 \le R(n)+\frac1n.
`
At integers, Robbins' stepwise bound in `Stirling.log_stirlingSeq_sdiff_le` gives
$$`
 R(n)-R(n+1)\le\frac{1}{12n(n+1)}\le\frac1n-\frac1{n+1}.
`
Thus $`R(n)-1/n` increases to zero. The lower bound
`Stirling.sqrt_pi_le_stirlingSeq` also gives $`R(n)\ge0`.
For $`n=\lfloor x\rfloor\ge3`, both $`1/n` and $`1/(n-1)` are
at most $`2/x`. The interpolation bounds now give $`|R(x)|\le4/x`
and hence $`R(x_t)\to0`.
:::

:::lemma_ "uniform_logGamma_stirling" (lean := "ComparatorAdaptiveNetworkRegret.logGamma_stirling_shifted_bound, ComparatorAdaptiveNetworkRegret.logGamma_stirling_shifted_error, ComparatorAdaptiveNetworkRegret.logGamma_stirling_bounded_shift")
Let $`y_t\to+\infty` and suppose $`|a_t|\le C` eventually. Then
$$`
 \log\Gamma(y_t+a_t)
 =(y_t+a_t-\tfrac12)\log y_t-y_t+\tfrac12\log(2\pi)+O(1/y_t).
`
The bound on the remainder is uniform over all shifts in $`[-C,C]`.
:::

:::proof "uniform_logGamma_stirling" (uses := "real_gamma_stirling_kernel")
Write $`x=y+a` and take $`y\ge\max(6,2C)`, so $`x\ge y/2\ge3`.
The unshifted error satisfies $`|R(x)|\le4/x\le8/y`.
Changing the logarithm in the main term from $`\log x` to $`\log y`
contributes $`\delta=(x-\tfrac12)\log(x/y)-a`. Apply
$`1-u^{-1}\le\log u\le u-1` at $`u=x/y` to obtain
$$`
 -\frac{a}{2x}\le\delta\le\frac{a^2-a/2}{y}.
`
Since $`|a|\le C`, this gives $`|\delta|\le(C^2+C)/y`.
The two bounds give the stated error. In the KT ray estimates below,
the additive constant and this error together are $`O(1)`.
:::

:::lemma_ "moving_Gamma_ratio" (lean := "ComparatorAdaptiveNetworkRegret.Gamma_ratio_tendsto")
Suppose
$$`
 y_t\to+\infty,
 \qquad a_t\to a,
 \qquad b_t\to b.
`
Then
$$`
 \frac{\Gamma(y_t+a_t)}
 {\Gamma(y_t+b_t)\,y_t^{\,a_t-b_t}}
 \longrightarrow1.
`
The real power is Mathlib's `Real.rpow`, and the conclusion is
`Tendsto ... atTop (nhds 1)`.
:::

:::proof "moving_Gamma_ratio" (uses := "real_gamma_stirling_kernel")
Both shifted base sequences tend to infinity.  Apply
{bpref "real_gamma_stirling_kernel"}[the vanishing-remainder kernel] to the
numerator and denominator, obtaining remainders $`r_A,r_B\to0`.  The local
helper `tendsto_mul_log_one_add_div` uses differentiability of `Real.log` at
one, via `HasDerivAt.isLittleO`, to prove
$$`
 y_t\log(1+a_t/y_t)\to a
`
and the analogous limit for $`b_t`.  Since the remaining bounded factors
multiply $`\log(1+a_t/y_t)\to0`, this yields
$$`
 (y_t+a_t-\tfrac12)\log(1+a_t/y_t)-a_t\to0,
`
with the analogous denominator correction.  On the eventual set where
$`y_t`, $`y_t+a_t`, and $`y_t+b_t` are positive, expand both shifted logarithms
using $`y_t+a_t=y_t(1+a_t/y_t)`.  Combining the two remainders and corrections
gives
$`\log\Gamma(y_t+a_t)-\log\Gamma(y_t+b_t)-(a_t-b_t)\log y_t\to0`.
Continuity of `Real.exp`, Gamma positivity, `Real.exp_log`, and
`Real.rpow_def_of_pos` convert this logarithmic limit to the stated quotient.
:::

:::lemma_ "kt_rate_calculus" (uses := "kt_ray_rate") (lean := "ComparatorAdaptiveNetworkRegret.ktRate_hasDerivAt, ComparatorAdaptiveNetworkRegret.ktRate_strictMonoOn, ComparatorAdaptiveNetworkRegret.ktRate_pos")
On $`-1<s<1`,
$$`
 I'(s)=\operatorname{atanh}(s).
`
Consequently $`I` is strictly increasing on $`(0,1)` and
$`I(s)>0` for every $`0<s<1`.
:::

:::proof "kt_rate_calculus"
Differentiate both terms of
$`I(s)=\tfrac{1+s}{2}\log(1+s)+
\tfrac{1-s}{2}\log(1-s)` with `HasDerivAt.mul`, `HasDerivAt.log`, and the
chain rule.  The domain assumption supplies $`1\pm s\ne0`.  Ring
normalization cancels the constant derivatives, leaving
$`\tfrac12(\log(1+s)-\log(1-s))`; rewrite this with Mathlib's formula for
`Real.artanh` on $`(-1,1)`.
For strict monotonicity, apply `strictMonoOn_of_deriv_pos` to the convex set
$`(0,1)`.  Continuity comes from `ktRate_hasDerivAt`, and its derivative is
positive by `Real.artanh_pos`.  To prove positivity at $`s`, repeat the same
argument on the closed interval $`[0,s]`; this includes the endpoint zero,
where `simp [ktRate]` gives $`I(0)=0`, and strict monotonicity yields
$`I(0)<I(s)`.
:::

:::lemma_ "kt_ray_log_growth" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPrediction_log_ray_growth")
Fix $`\varepsilon>0`, $`0<s<1`, and an eventually bounded sequence $`b_t`.
Then
$$`
 \log h_t^{\mathrm{KT}}(st+b_t)
 -\left(tI(s)-\frac12\log t\right)=O(1)
`
as a sequence on $`\mathbb N` along `atTop`.
:::

:::proof "kt_ray_log_growth" (uses := "uniform_logGamma_stirling,kt_rate_calculus")
Ignore the finite prefix on which $`t=0` or a Gamma argument is nonpositive.
Unfold `ktPrediction` and `ktPotential`; the two Gamma arguments have the form
$$`
 \frac{1+s}{2}t+O(1),
 \qquad
 \frac{1-s}{2}t+O(1).
`
Apply {bpref "uniform_logGamma_stirling"}[] to both and to the denominator
$`\Gamma(t)`.  Rewrite logs of positive products and quotients only after
recording eventual positivity of $`\varepsilon`, $`t`, and all Gamma factors.
Collect coefficients of $`t\log t`, $`t`, and $`\log t`; the first two
unwanted families cancel.  The entropy terms are exactly $`tI(s)` and the
remaining polynomial term is $`-\tfrac12\log t`.  Constant logarithms and all
bounded-shift contributions combine using the `IsBigO` calculus.
:::

:::lemma_ "kt_ray_two_sided_bounds" (lean := "ComparatorAdaptiveNetworkRegret.ktPrediction_ray_bounds")
Under the same hypotheses, there exist constants $`c,C>0` such that
eventually
$$`
 c\varepsilon\frac{e^{tI(s)}}{\sqrt t}
 \le h_t^{\mathrm{KT}}(st+b_t)
 \le C\varepsilon\frac{e^{tI(s)}}{\sqrt t}.
`
The constants are existentially quantified after $`\varepsilon,s,b`, and the
two inequalities hold on one common eventual set.
:::

:::proof "kt_ray_two_sided_bounds" (uses := "kt_ray_log_growth")
Unpack the `IsBigO` conclusion of {bpref "kt_ray_log_growth"}[] against the
constant sequence to obtain an eventual bound $`|E_t|\le K`.  On the same
eventual set, boundedness of the shift puts the state strictly between zero
and $`t`, so positivity of all Gamma factors gives a positive prediction.
Rewrite
$`\exp(-\tfrac12\log t)=1/\sqrt t` using `Real.log_sqrt`, then exponentiate the
two inequalities $`-K\le E_t\le K`.  The checked witnesses are
$`c=e^{-K}/\varepsilon` and $`C=e^K/\varepsilon`; their positivity uses
$`\varepsilon>0`, and `Real.exp_log` converts the logarithmic bounds back to
the stated prediction inequalities.
:::

:::lemma_ "kt_fixed_shift_sensitivity" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPrediction_shift_ratio_tendsto")
For $`\varepsilon>0`, $`0<s<1`, constants $`b_1,b_2`, and error sequences
$`e_{1,t}\to0`, $`e_{2,t}\to0`,
$$`
 \frac{h_t^{\mathrm{KT}}(st+b_1+e_{1,t})}
      {h_t^{\mathrm{KT}}(st+b_2+e_{2,t})}
 \longrightarrow
 \exp\!\left((b_1-b_2)\operatorname{atanh}s\right).
`
Every convergence hypothesis and the target neighborhood filter is explicit
in the Lean theorem.
:::

:::proof "kt_fixed_shift_sensitivity" (uses := "moving_Gamma_ratio")
Unfold the two predictions and cancel their common $`\varepsilon`, power of
two, $`\pi`, and $`\Gamma(t)` factors.  Four Gamma factors remain, with bases
asymptotic to $`(1+s)t/2` and $`(1-s)t/2`.  Apply
{bpref "moving_Gamma_ratio"}[] to the two corresponding quotients; the errors
converge to zero, so their shifts converge to constants.  Combine the two
real powers.  Their limiting exponent is
$$`
 \frac{b_1-b_2}{2}\log\frac{1+s}{1-s}
 =(b_1-b_2)\operatorname{atanh}s.
`
The remaining ratio of the leading state factors tends to one.  Use
`Tendsto.mul`, `Tendsto.div`, continuity of `Real.exp`, and eventual
nonzeroness of all denominators to assemble the limit.
:::

:::lemma_ "independent_ray_separation" (uses := "independent_closed_trace") (lean := "ComparatorAdaptiveNetworkRegret.independent_high_log_growth, ComparatorAdaptiveNetworkRegret.independent_low_log_growth, ComparatorAdaptiveNetworkRegret.independent_ktRate_gap_pos, ComparatorAdaptiveNetworkRegret.independent_log_prediction_ratio_growth, ComparatorAdaptiveNetworkRegret.independent_prediction_ratio_tendsto_atTop")
The two independent predictions satisfy
$$`
 \log x_{H,t}=tI(17/18)-\tfrac12\log t+O(1).
`
$$`
 \log x_{L,t}=tI(1/18)-\tfrac12\log t+O(1).
`
Moreover
$$`
 \Delta I=I(17/18)-I(1/18)>0,
 \qquad
 \log(x_{H,t}/x_{L,t})-t\Delta I=O(1),
`
and $`x_{H,t}/x_{L,t}\to+\infty` in the filter sense
`Tendsto ... atTop atTop`.
:::

:::proof "independent_ray_separation" (uses := "kt_ray_log_growth,kt_rate_calculus")
Rewrite
$`(17/18)(t-1)=(17/18)t-17/18` and similarly for $`1/18`; apply
{bpref "kt_ray_log_growth"}[] with constant bounded shifts.  Both slopes lie in
$`(0,1)`, and strict monotonicity from {bpref "kt_rate_calculus"}[] gives the
positive rate gap.  Subtract the two `IsBigO` expansions; the
$`-\tfrac12\log t` terms cancel, and positivity of the predictions eventually
turns the difference of logs into the log of their ratio.  A bounded error
added to $`t\Delta I` tends to $`+\infty`; compose with `Real.tendsto_exp_atTop`
and use eventual `exp_log` to obtain the ratio limit.
:::

:::theorem "independent_KT_failure" (uses := "independent_cumulative_regret") (lean := "ComparatorAdaptiveNetworkRegret.independent_networkRegret_exponential_lower_bound, ComparatorAdaptiveNetworkRegret.independent_networkRegret_diverges")
For every $`\varepsilon>0`, there are $`c>0` and $`T_0\ge1` such that, for
every $`T\ge T_0`,
$$`
 c\varepsilon\frac{\exp(I(17/18)T)}{\sqrt T}
 \le R_T^{\mathrm{ind}}(\varepsilon).
`
In particular,
$$`
 \frac{R_T^{\mathrm{ind}}(\varepsilon)}{T}\longrightarrow+\infty.
`
The Lean quantifier order is
$`\forall\varepsilon>0,\ \exists c>0,\ \exists T_0\ge1,\
\forall T\ge T_0`; neither “eventually” nor the polynomial factor is hidden.
:::

:::proof "independent_KT_failure" (uses := "independent_exact_regret,independent_ray_separation,kt_ray_two_sided_bounds,kt_rate_calculus")
By {bpref "independent_ray_separation"}[], eventually
$`x_{H,t}/x_{L,t}\ge74`.  Positivity of $`x_{L,t}` and
{bpref "independent_exact_regret"}[] then give
$`r_t^{\mathrm{net}}(0)\ge x_{H,t}/144`.  Apply the lower half of
{bpref "kt_ray_two_sided_bounds"}[] to the high ray.  Choose a common tail index
$`T_1`; all summands on that tail are nonnegative.  In the cumulative sum,
retain the final tail summand and bound the fixed prefix below by a constant.
Increase $`T_0` until the exponential final term dominates the absolute value
of that prefix, decreasing $`c` if necessary.  This proves the displayed
lower bound with the exact finite-horizon indexing.
For divergence, {bpref "kt_rate_calculus"}[] gives $`I(17/18)>0`.  Mathlib's
`tendsto_exp_mul_div_rpow_atTop`, specialized to power $`3/2`, yields
$`e^{I T}/T^{3/2}\to+\infty`; combine it with the positive constant lower
bound and apply `Filter.tendsto_atTop_mono'`.
:::

The second construction inserts one symmetric doubly stochastic averaging
step after each gradient update.  It keeps the state gap bounded, but KT turns
that bounded additive gap into a persistent multiplicative prediction gap.

:::definition "two_node_mixing_matrices" (uses := "counterexample_coordinates") (lean := "ComparatorAdaptiveNetworkRegret.CounterexampleMatrix, ComparatorAdaptiveNetworkRegret.symmetricTwoNodeMatrix, ComparatorAdaptiveNetworkRegret.counterexampleMixingMatrix, ComparatorAdaptiveNetworkRegret.counterexampleMixingMatrix_entries, ComparatorAdaptiveNetworkRegret.IsConnectedSymmetricDoublyStochastic, ComparatorAdaptiveNetworkRegret.counterexampleMixingMatrix_valid")
For a desired disagreement eigenvalue $`\rho`, define
$$`
 M(\rho)=\frac12
 \begin{pmatrix}1+\rho&1-\rho\\1-\rho&1+\rho\end{pmatrix}.
`
The fixed counterexample uses $`\rho=9/10`, hence diagonal entries $`19/20`
and off-diagonal entries $`1/20`.  The bundled matrix predicate asserts, in
order: entrywise nonnegativity, symmetry, every row sum one, every column sum
one, and strictly positive $`H,L` entry.  The last condition is connectedness
for this two-node support.
:::

:::proof "two_node_mixing_matrices"
Enumerate the four entries with `fin_cases i <;> fin_cases j` and unfold
`symmetricTwoNodeMatrix`; `norm_num` proves the displayed values and
nonnegativity.  Function extensionality plus the same enumeration proves
`M.transpose = M`.  Each row and column sum has two terms; use
`Fin.sum_univ_two` and `norm_num`.  The off-diagonal entry is $`1/20>0`.
:::

:::definition "mixed_state_recursion" (uses := "two_node_mixing_matrices,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.mixingStep, ComparatorAdaptiveNetworkRegret.mixedState, ComparatorAdaptiveNetworkRegret.mixedPrediction, ComparatorAdaptiveNetworkRegret.gossipGradient")
One update is
$$`
 \operatorname{step}_M(S,g)=M(S-g).
`
The recursion starts at $`S_0=0` and its successor step consumes the
one-based gradient $`g_{t+1}`.  Its round-$`t` prediction is
$`h_t^{\mathrm{KT}}(S_{t-1,i})`.  The counterexample again prescribes the
constant profile
$`g_t=(-17/18,-1/18)`.
:::

:::lemma_ "mean_disagreement_recursion" (uses := "counterexample_coordinates,mixed_state_recursion") (lean := "ComparatorAdaptiveNetworkRegret.counterexampleMixingStep_mean_disagreement, ComparatorAdaptiveNetworkRegret.gossipGradient_mean_disagreement, ComparatorAdaptiveNetworkRegret.gossipState_mean_disagreement_recurrence")
For arbitrary $`S,g`, the fixed matrix satisfies
$$`
 m(M(S-g))=m(S)-m(g),
 \qquad
 d(M(S-g))=\frac9{10}(d(S)-d(g)).
`
The prescribed gradient has $`m(g)=-1/2` and $`d(g)=-4/9`, so the actual
recursion is
$$`
 m_{t+1}=m_t+\frac12,
 \qquad
 d_{t+1}=\frac9{10}\left(d_t+\frac49\right).
`
:::

:::proof "mean_disagreement_recursion"
Expand `Matrix.mulVec` over `Fin 2`, rewriting each finite sum as its two
terms.  Substitute the four matrix entries and the definitions of mean and
half-disagreement; both identities are ring equalities.  Compute the two
gradient statistics by unfolding `twoNodeProfile` and `norm_num`.  Finally
unfold the successor equation of `mixedState`, rewrite it with the generic
matrix identity, and substitute the two gradient values.  Keep the generic
linear algebra identity separate so the recursive theorem uses only `rw` and
`ring`.
:::

:::definition "gossip_closed_state" (uses := "mean_disagreement_recursion") (lean := "ComparatorAdaptiveNetworkRegret.gossipMeanState, ComparatorAdaptiveNetworkRegret.gossipDisagreementState, ComparatorAdaptiveNetworkRegret.gossipClosedState, ComparatorAdaptiveNetworkRegret.gossipHighState, ComparatorAdaptiveNetworkRegret.gossipLowState")
After $`t` updates, set
$$`
 m_t=\frac t2,
 \qquad
 d_t=4\left(1-(9/10)^t\right),
 \qquad
 S_t=(m_t+d_t,m_t-d_t).
`
Thus the states immediately before round $`t` are
$$`
 S_{H,t-1}=\frac{t-1}{2}+4\left(1-(9/10)^{t-1}\right).
`
$$`
 S_{L,t-1}=\frac{t-1}{2}-4\left(1-(9/10)^{t-1}\right).
`
:::

:::lemma_ "gossip_exact_state" (uses := "gossip_closed_state") (lean := "ComparatorAdaptiveNetworkRegret.gossip_mixedState_eq_closedState")
For every $`t\in\mathbb N`, the recursively generated state is exactly the
closed profile in {bpref "gossip_closed_state"}[].
:::

:::proof "gossip_exact_state"
Induct on $`t`.  At zero, apply `funext`, split the `Fin 2` coordinate with
`fin_cases`, and simplify the zero state and the closed form.  At a successor,
rewrite the recursive state with the induction hypothesis and again use
function extensionality and `fin_cases`.  Expanding `mixingStep`,
`Matrix.mulVec`, and `Fin.sum_univ_two` exposes the two entries of the fixed
matrix and the two coordinates of the prescribed gradient.  After rewriting
`pow_succ`, each coordinate of the claimed closed form is the same ring
identity.  Thus the checked proof works entrywise; the mean/disagreement
recurrence above records the conceptual diagonalization but is not invoked by
this induction.
:::

:::lemma_ "gossip_state_bounds" (uses := "kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.gossip_state_gap, ComparatorAdaptiveNetworkRegret.gossip_state_gap_lt_eight, ComparatorAdaptiveNetworkRegret.gossip_states_mem_predictionDomain")
For $`t\ge1`, the high-minus-low state gap is exactly
$$`
 8\left(1-(9/10)^{t-1}\right)<8.
`
Both coordinates nevertheless remain in the legal KT prediction interval
$`[-(t-1),t-1]`.
:::

:::proof "gossip_state_bounds"
The gap identity follows by subtracting the two closed formulas.  Since
$`0<9/10<1`, `pow_pos` gives strict positivity of every finite power, so the
gap is strictly below eight.  For prediction-domain membership, put
$`n=t-1`.  Bernoulli's inequality `one_add_mul_le_pow` at $`-1/10` gives
$$`
 1-\frac n{10}\le(9/10)^n,
`
while `pow_le_one₀` gives $`(9/10)^n\le1`.  Substitute these two bounds into
the explicit high and low states, rewrite domain membership as two `abs_le`
goals, and discharge the four linear inequalities with `nlinarith`.
:::

:::definition "gossip_closed_predictions" (uses := "gossip_closed_state,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.gossipHighPrediction, ComparatorAdaptiveNetworkRegret.gossipLowPrediction, ComparatorAdaptiveNetworkRegret.gossipPrediction, ComparatorAdaptiveNetworkRegret.gossip_mixedPrediction_eq, ComparatorAdaptiveNetworkRegret.gossip_prediction_order")
Define
$$`
 x_{H,t}=h_t^{\mathrm{KT}}(S_{H,t-1}),
 \qquad
 x_{L,t}=h_t^{\mathrm{KT}}(S_{L,t-1}).
`
For $`t\ge1`, these equal the predictions obtained from the recursive mixed
state.  For $`\varepsilon>0` and $`t\ge2`,
$`0<x_{L,t}<x_{H,t}`.
:::

:::proof "gossip_closed_predictions" (uses := "gossip_exact_state,gossip_state_bounds,kt_prediction_positive_monotonicity")
The trajectory equality is `funext i` followed by unfolding
`mixedPrediction` and rewriting the state with
{bpref "gossip_exact_state"}[].  For ordering, first use
{bpref "gossip_state_bounds"}[] to place both inputs in the legal domain.
With $`n=t-1>0`, Bernoulli's inequality gives positivity of the low state,
and `pow_lt_one₀` gives strict positivity of its gap to the high state.
Convert the absolute domain bounds to membership in $`[0,t-1]`.  Applying
{bpref "kt_prediction_positive_monotonicity"}[strict KT monotonicity] first to
$`0<S_{L,t-1}` and then to $`S_{L,t-1}<S_{H,t-1}` proves the two claims; the
prediction at state zero simplifies to zero.
:::

:::definition "gossip_precomputed_losses" (uses := "two_node_kink_construction,gossip_closed_predictions") (lean := "ComparatorAdaptiveNetworkRegret.gossipHighLoss, ComparatorAdaptiveNetworkRegret.gossipLowLoss, ComparatorAdaptiveNetworkRegret.gossipLoss")
Use {bpref "two_node_kink_construction"}[the same loss prescription], with the
closed-form predictions of the gossip recursion determining the kinks.
:::

:::proposition "gossip_oracle_validity" (uses := "gossip_precomputed_losses,gossip_closed_predictions") (lean := "ComparatorAdaptiveNetworkRegret.gossip_losses_uniformlyBounded, ComparatorAdaptiveNetworkRegret.gossip_gradient_isSubgradient, ComparatorAdaptiveNetworkRegret.gossip_gradient_isSubgradient_mixed, ComparatorAdaptiveNetworkRegret.gossip_loss_zero")
Every gossip loss is convex with globally unit-bounded subgradients.  For
$`t\ge1`, the prescribed gradient is a valid supporting slope at the
closed-form prediction; for $`\varepsilon>0` it is therefore also valid at the
actual recursively mixed prediction.  Both losses vanish at comparator zero.
:::

:::proof "gossip_oracle_validity" (uses := "counterexample_loss_validity,gossip_closed_predictions")
Split on the node and on $`t=1`.  The affine cases use the affine validity
lemma.  In the tail low-node case, the selected value $`-1/18` is the left
slope at the kink, so {bpref "counterexample_loss_validity"}[] applies.  Rewrite
the actual prediction by {bpref "gossip_closed_predictions"}[the recursive
prediction equality] to transfer oracle validity.  For the zero-value claim,
positivity of the low prediction selects the left branch; round one is a
separate `simp` case.  All rational side conditions are `norm_num`.
:::

:::lemma_ "gossip_exact_round_benchmarks" (uses := "network_regret,local_regret_benchmark,gossip_closed_predictions") (lean := "ComparatorAdaptiveNetworkRegret.gossip_networkRoundRegret_eq, ComparatorAdaptiveNetworkRegret.gossip_networkRoundRegret_one, ComparatorAdaptiveNetworkRegret.gossip_localRoundRegret_eq, ComparatorAdaptiveNetworkRegret.gossip_localRoundRegret_neg")
The first network-regret term is zero.  For every $`t\ge2`,
$$`
 r_t^{\mathrm{net}}(0)=\frac{x_{H,t}-37x_{L,t}}{72},
 \qquad
 r_t^{\mathrm{loc}}(0)
 =-\frac{17x_{H,t}+x_{L,t}}{36}<0.
`
Thus the own-node benchmark is favorable on exactly the rounds whose
cross-evaluations eventually cause the network benchmark to explode.
:::

:::proof "gossip_exact_round_benchmarks" (uses := "gossip_oracle_validity")
Enumerate `Fin 2` in the definitions of both regrets.  Use
$`x_{H,t}>x_{L,t}>0` to select the right branch when the low loss is evaluated
at the high prediction and the kink branch at the low prediction.  Substitute
the zero comparator values and close both coefficient calculations with
`ring`.  Strict negativity of local regret follows from positivity of both
predictions and positive coefficients; after rewriting the exact local formula,
`nlinarith` closes the strict inequality.
:::

:::definition "gossip_cumulative_regret" (uses := "gossip_exact_round_benchmarks") (lean := "ComparatorAdaptiveNetworkRegret.gossipNetworkRegret")
The cumulative network regret with one gossip step is
$$`
 R_T^{\mathrm{gossip}}(\varepsilon)
 =\sum_{k<T}r_{k+1}^{\mathrm{net}}(0).
`
:::

:::lemma_ "gossip_cumulative_regret_bridge" (uses := "network_regret,gossip_cumulative_regret") (lean := "ComparatorAdaptiveNetworkRegret.gossipNetworkRegret_eq_networkRegret")
For every horizon, this range sum is the generic `networkRegret` on
$`\operatorname{Fin}T`:
$$`
 R_T^{\mathrm{gossip}}(\varepsilon)
 =\operatorname{networkRegret}
   \bigl((k\mapsto\ell^{\mathrm{gossip}}_{k+1}),
         (k\mapsto x^{\mathrm{gossip}}_{k+1}),0\bigr).
`
:::

:::proof "gossip_cumulative_regret_bridge"
Unfold `gossipNetworkRegret` and `networkRegret`, then apply
`Fin.sum_univ_eq_sum_range`.  After reducing the value coercion of each
$`k:\operatorname{Fin}T`, the summands on the two sides are syntactically
identical.  This also proves the empty-horizon case without a separate split.
:::

:::lemma_ "gossip_prediction_asymptotics" (uses := "gossip_closed_state") (lean := "ComparatorAdaptiveNetworkRegret.gossip_low_log_growth, ComparatorAdaptiveNetworkRegret.gossip_prediction_ratio_tendsto")
The low prediction lies on the $`s=1/2` ray:
$$`
 \log x_{L,t}=tI(1/2)-\frac12\log t+O(1).
`
The high-to-low prediction ratio has the precise limit
$$`
 \frac{x_{H,t}}{x_{L,t}}\longrightarrow81.
`
:::

:::proof "gossip_prediction_asymptotics" (uses := "kt_ray_log_growth,kt_fixed_shift_sensitivity")
Write $`q=9/10`.  The two state formulas become
$$`
 S_{H,t-1}=\frac t2+\frac72-4q^{t-1},
 \qquad
 S_{L,t-1}=\frac t2-\frac92+4q^{t-1}.
`
The geometric errors tend to zero because $`|q|<1`.  Apply
{bpref "kt_ray_log_growth"}[] to the low state with bounded shift, and apply
{bpref "kt_fixed_shift_sensitivity"}[] with
$`s=1/2`, $`b_1=7/2`, and $`b_2=-9/2`.  The shift difference is eight.
Using
$`\operatorname{atanh}(1/2)=\tfrac12\log3`, the target is
$`\exp(4\log3)=3^4=81`; prove this with the `Real.artanh` log formula,
`Real.exp_nat_mul`, and `Real.exp_log (by norm_num : 0 < (3 : Real))`.
:::

:::lemma_ "gossip_eventual_round_lower_bound" (lean := "ComparatorAdaptiveNetworkRegret.gossip_roundRegret_eventually_lower")
For every $`\varepsilon>0`, eventually along `atTop`,
$$`
 \frac{x_{L,t}}4\le r_t^{\mathrm{net}}(0).
`
:::

:::proof "gossip_eventual_round_lower_bound" (uses := "gossip_exact_round_benchmarks,gossip_prediction_asymptotics")
The ratio limit $`x_H/x_L\to81` implies eventually
$`x_H/x_L\ge55`; use the neighborhood
`Set.Ioi 55` of $`81`.  Eventually $`x_L>0`, so clear its denominator and
obtain $`x_H\ge55x_L`.  Substitute the exact formula
$`(x_H-37x_L)/72`; the target reduces to
$`55-37\ge18`.  Synchronize the ratio bound, positivity, and $`t\ge2` with
`Filter.Eventually.and` before rewriting.
:::

:::theorem "one_gossip_step_exponential_failure" (uses := "gossip_cumulative_regret") (lean := "ComparatorAdaptiveNetworkRegret.gossip_networkRegret_exponential_lower_bound, ComparatorAdaptiveNetworkRegret.gossip_networkRegret_diverges, ComparatorAdaptiveNetworkRegret.one_gossip_step_counterexample")
For every $`\varepsilon>0`, there are $`c>0` and $`T_0\ge1` such that
$$`
 c\varepsilon\frac{\exp(I(1/2)T)}{\sqrt T}
 \le R_T^{\mathrm{gossip}}(\varepsilon)
 \qquad(T\ge T_0),
`
and
$`R_T^{\mathrm{gossip}}(\varepsilon)/T\to+\infty`.
The bundled Lean theorem additionally states, before these two conclusions,
that for every $`t\ge1` and each node the precomputed loss has globally
unit-bounded subgradients and the prescribed gradient is valid at the actual
mixed prediction.  This makes the adversarial construction, the quantitative
lower bound, and divergence one self-contained theorem.
:::

:::proof "one_gossip_step_exponential_failure" (uses := "gossip_eventual_round_lower_bound,kt_ray_two_sided_bounds,independent_KT_failure,kt_rate_calculus,gossip_oracle_validity")
Intersect the eventual lower bound in
{bpref "gossip_eventual_round_lower_bound"}[] with the lower KT ray bound for
$`x_{L,t}` at $`s=1/2`.  As in {bpref "independent_KT_failure"}[], retain the
last nonnegative tail term of the finite sum and absorb the fixed prefix by
increasing $`T_0`.  Positivity of $`I(1/2)` follows from
{bpref "kt_rate_calculus"}[], and exponential-over-$`T^{3/2}` growth gives
divergence of the horizon average.  Assemble the bundled statement using
{bpref "gossip_oracle_validity"}[] for the first conjunct and the two results
just proved for the remaining conjuncts.
:::

Finally, the matrix depends on the requested number of gossip steps.
The order of these quantifiers is part of the theorem and
is not interchangeable.

:::definition "gossip_step_dependent_matrix" (uses := "two_node_mixing_matrices") (lean := "ComparatorAdaptiveNetworkRegret.gossipStepDisagreementEigenvalue, ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix, ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_valid")
For a positive integer $`s`, define
$$`
 \eta_s=(9/10)^{1/s},
 \qquad
 M_s=M(\eta_s).
`
Lean uses `Real.rpow (9 / 10) (1 / (s : Real))`.  For every $`s\ge1`, $`0<\eta_s<1`,
so $`M_s` is connected, symmetric, and doubly stochastic.
:::

:::proof "gossip_step_dependent_matrix"
From $`0<9/10<1` and $`s>0`, prove
$`0<(1:(\mathbb R))/(s:\mathbb R)` and use monotonicity and positivity of
`Real.rpow` to obtain $`0<\eta_s<1`.  The entries
$`(1\pm\eta_s)/2` are then nonnegative and the off-diagonal one is strictly
positive.  Symmetry and the row and column sums are structural ring
identities, proved exactly as for the fixed matrix.
:::

:::lemma_ "gossip_step_matrix_power" (uses := "gossip_step_dependent_matrix,two_node_mixing_matrices") (lean := "ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_pow")
For every $`s\ge1`, exactly $`s` gossip steps reproduce the fixed mixing operator:
$$`
 M_s^s=M(9/10).
`
:::

:::proof "gossip_step_matrix_power"
First prove the entrywise multiplication identity
$$`
 M(\rho)M(\sigma)=M(\rho\sigma).
`
Apply matrix extensionality, split both `Fin 2` indices, expand
`Matrix.mul_apply` with `Fin.sum_univ_two`, and finish each entry with `ring`.
Induction on the natural exponent then gives $`M(\rho)^n=M(\rho^n)`; the zero
case is another four-entry simplification and the successor uses the
multiplication identity.  Unfolding $`M_s` reduces the theorem to
$`((9/10)^{1/s})^s=9/10`.  Rewrite the exponent as the inverse of the natural
cast and apply `Real.rpow_inv_natCast_pow`, using $`s\ne0` from $`1\le s`.
:::

:::definition "multi_step_trace" (uses := "mixed_state_recursion,gossip_precomputed_losses") (lean := "ComparatorAdaptiveNetworkRegret.multiStepPrediction, ComparatorAdaptiveNetworkRegret.multiStepNetworkRegret")
With gossip matrix $`M` and exactly $`s` gossip steps, the effective online
operator is $`M^s`.  `multiStepPrediction` runs the same mixed-state recursion
with that operator, and
$$`
 R_T^{(M,s)}(\varepsilon)
 =\sum_{k<T}r_{k+1}^{\mathrm{net}}(0)
`
uses the same precomputed gossip losses.
:::

:::lemma_ "multi_step_cumulative_regret_bridge" (uses := "network_regret,multi_step_trace") (lean := "ComparatorAdaptiveNetworkRegret.multiStepNetworkRegret_eq_networkRegret")
For arbitrary $`M,s,T`, the range sum for multiple gossip steps equals the
foundational finite-trace regret:
$$`
 R_T^{(M,s)}(\varepsilon)
 =\operatorname{networkRegret}
   \bigl((k\mapsto\ell^{\mathrm{gossip}}_{k+1}),
         (k\mapsto x^{(M,s)}_{k+1}),0\bigr).
`
Here both functions supplied to `networkRegret` have domain `Fin T`.
Thus the counterexample-specific quantity differs from `networkRegret` only
in presentation and one-based indexing, not in its mathematical benchmark.
:::

:::proof "multi_step_cumulative_regret_bridge"
Unfold `multiStepNetworkRegret` and `networkRegret`.  Convert the `Fin T` sum to
the corresponding `Finset.range T` sum with `Fin.sum_univ_eq_sum_range` after
reversing the equality.  The theorem instantiates its summand with
`networkRoundRegret (gossipLoss ε (k + 1))
  (multiStepPrediction ε M s (k + 1)) 0`, so the equality closes directly,
including at $`T=0`.
:::

:::lemma_ "gossip_step_trace_reduction" (uses := "multi_step_trace,gossip_closed_predictions") (lean := "ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_prediction_eq, ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_gradient_isSubgradient, ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_networkRegret_eq, ComparatorAdaptiveNetworkRegret.gossipStepMixingMatrix_exponential_lower_bound")
Fix $`s\ge1`.  With $`M_s`, the prediction after $`s` gossip steps equals the
closed prediction with one gossip step for every $`t\ge1`.
Thus the prescribed gradient is a valid subgradient there.  For every horizon,
$$`
 R_T^{(M_s,s)}(\varepsilon)=R_T^{\mathrm{gossip}}(\varepsilon),
`
and for every $`\varepsilon>0` it inherits constants $`c>0`, $`T_0\ge1`
such that
$$`
 c\varepsilon\frac{\exp(I(1/2)T)}{\sqrt T}
 \le R_T^{(M_s,s)}(\varepsilon)
 \qquad(T\ge T_0).
`
:::

:::proof "gossip_step_trace_reduction" (uses := "gossip_step_matrix_power,gossip_oracle_validity,one_gossip_step_exponential_failure")
Rewrite $`M_s^s` with {bpref "gossip_step_matrix_power"}[].  The prediction equality
is then definitional after unfolding `multiStepPrediction`.  Transfer oracle
validity through this pointwise equality.  For cumulative regret, unfold both
sums and use `Finset.sum_congr`; each summand agrees after rewriting the
prediction.  The exponential lower bound follows by rewriting this regret
equality in {bpref "one_gossip_step_exponential_failure"}[the bound with one gossip step].
:::

:::corollary "no_uniform_finite_gossip_step_count" (uses := "gossip_step_dependent_matrix") (lean := "ComparatorAdaptiveNetworkRegret.no_graphIndependent_finite_gossip_step_count")
The exact Lean quantifier order is
$$`
 \begin{aligned}
 &\forall s\in\mathbb N,\ s\ge1,\quad \exists M,\\
 &\operatorname{Valid}(M)\ \wedge\ M^s=M(9/10)\ \wedge\\
 &\forall\varepsilon>0,\quad \mathcal C(s,M,\varepsilon),
 \end{aligned}
`
where $`\mathcal C` asserts all of the following:

* for every $`t\ge1` and node $`i`, the loss is convex with globally
  unit-bounded subgradients and the prescribed gradient supports it at the
  prediction with $`s` gossip steps;
* there exist $`c>0` and $`T_0\ge1` such that the explicit
  $`e^{I(1/2)T}/\sqrt T` lower bound holds for all $`T\ge T_0`;
* $`R_T^{(M,s)}(\varepsilon)/T\to+\infty` along `atTop`.

In particular, $`M` is chosen after $`s` but before $`\varepsilon`, while
$`c,T_0` may be chosen after $`\varepsilon`.  The statement does not
assert the existence of one fixed connected matrix that defeats every finite
number of gossip steps.
:::

:::proof "no_uniform_finite_gossip_step_count" (uses := "gossip_step_matrix_power,gossip_step_trace_reduction,gossip_step_dependent_matrix,gossip_oracle_validity,one_gossip_step_exponential_failure")
Given $`s\ge1`, choose $`M=M_s`.  Supply matrix validity from
{bpref "gossip_step_dependent_matrix"}[] and the power identity from
{bpref "gossip_step_matrix_power"}[].  Now fix $`\varepsilon>0`.  The loss and oracle
conjunct follows from {bpref "gossip_oracle_validity"}[] after rewriting the
predictions with {bpref "gossip_step_trace_reduction"}[].  The quantitative
bound is the final result of that same lemma.  Rewrite the cumulative regret
for $`s` gossip steps as the regret for one gossip step, then apply
the divergence statement in
{bpref "one_gossip_step_exponential_failure"}[].  Introduce quantifiers in this order
by choosing the matrix after the step count and before the endowment.
:::
