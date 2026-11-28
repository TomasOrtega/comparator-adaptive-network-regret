import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.KT

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Krichevsky--Trofimov Coin Betting" =>

This chapter instantiates the black-box transfer with both scalar
Krichevsky--Trofimov (KT) variants.  The formal trace is zero-indexed.  Lean's
`feedback t` is the manuscript's $`z_{t+1}`, while `ktState feedback t` is
$`S_t`.  The round action $`a_{t+1}` is `ktAction η feedback t`; it is chosen
before that feedback is observed.  Keeping this translation explicit prevents
the usual off-by-one error in the potential telescope. Wealth-based actions
use `ktWealthAction` with the same state and feedback indexing.

:::definition "kt_domains" (lean := "ComparatorAdaptiveNetworkRegret.ktPotentialDomain, ComparatorAdaptiveNetworkRegret.ktReachableStateDomain, ComparatorAdaptiveNetworkRegret.ktPredictionDomain")
For $`t\in\mathbb N`, distinguish the three intervals
$$`
 \begin{aligned}
 \mathcal D_t&=\{s:|s|<t+1\},\\
 \mathcal R_t&=\{s:|s|\le t\},\\
 \mathcal P_t&=\{s:|s|\le t-1\}.
 \end{aligned}
`
They are respectively the open Gamma domain of the time-$`t` potential, the
closed set of states reachable after $`t` unit feedbacks, and the legal state
set for the round-$`t` prediction.  The set $`\mathcal P_0` is empty because
its defining real inequality is $`|s|\le-1`; thus a statement about
$`h_t^{\mathrm{KT}}` always carries $`1\le t`.
:::

:::definition "kt_potential_prediction" (uses := "kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential, ComparatorAdaptiveNetworkRegret.ktPrediction")
For endowment $`\eta` define
$$`
 F_t^{\mathrm{KT}}(s)
 =\eta\frac{2^t
   \Gamma((t+1+s)/2)\Gamma((t+1-s)/2)}
  {\pi\Gamma(t+1)}.
`
$$`
 h_t^{\mathrm{KT}}(s)=\frac{s}{t}F_{t-1}^{\mathrm{KT}}(s).
`
The intended interfaces are $`s\in\mathcal D_t` for $`F_t^{\mathrm{KT}}` and
$`1\le t`, $`s\in\mathcal P_t` for $`h_t^{\mathrm{KT}}`.  Lean definitions are total
real functions, but no analytic theorem is meant to assign significance to
the Gamma expression outside these interfaces.  We suppress the endowment
argument for simplicity; it is understood from context.
:::

:::definition "kt_restricted_conjugate" (uses := "kt_domains,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktConjugate")
The terminal Fenchel expression used by the trace proof is
$$`
 {F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v)
 =\sup_{s\in\mathcal R_T}\bigl(vs-F_T^{\mathrm{KT}}(s)\bigr).
`
This is deliberately a *restricted* conjugate.  The terminal KT state is
known to lie in $`\mathcal R_T=[-T,T]`, and this closed interval is strictly
inside $`\mathcal D_T`; consequently this supremum sees only values at which
both Gamma arguments are positive.  An unrestricted supremum of Lean's total
function would instead depend on values at Gamma poles and on the arbitrary
totalization outside the paper domain.  Restriction changes none of the
Fenchel step actually consumed below, and it can only decrease a conventional
conjugate taken over a larger mathematically valid domain.
:::

:::definition "kt_trace_indexing" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktState, ComparatorAdaptiveNetworkRegret.ktAction, ComparatorAdaptiveNetworkRegret.extendFinFeedback, ComparatorAdaptiveNetworkRegret.IsKTTrace")
For a zero-based feedback stream $`z:\mathbb N\to\mathbb R`, set
$$`
 S_t=-\sum_{k<t}z_k,
 \qquad
 a_t^{\mathrm{Lean}}=h_{t+1}^{\mathrm{KT}}(S_t).
`
Thus `ktAction η z t` is the manuscript action $`a_{t+1}`.  A function on
`Fin T` is extended by zero only to feed this natural-number API; an action at
$`t<T` reads indices strictly below $`t`, so the chosen tail is irrelevant.
`IsKTTrace` records pointwise equality with these actions and is the finite,
causal trace specification used by the network theorem.
:::

:::definition "kt_ray_rate" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktRate")
For a positive state slope $`0<s<1`, the exponential rate appearing in
the manuscript's independent-KT analysis is
$$`
 I(s)=\frac{1+s}{2}\log(1+s)
     +\frac{1-s}{2}\log(1-s).
`
In particular, for bounded $`b_t`, Stirling's formula gives
$`\log h_t^{\mathrm{KT}}(st+b_t)=tI(s)-\tfrac12\log t+O(1)`.  The counterexample chapter
records this filter-precisely; the corrected network regret corollary itself
uses only the finite-horizon KT certificate.
:::

:::lemma_ "kt_domain_inclusions" (uses := "kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.ktReachableStateDomain_subset_potentialDomain, ComparatorAdaptiveNetworkRegret.ktPredictionDomain_subset_previous_potentialDomain, ComparatorAdaptiveNetworkRegret.ktPredictionDomain_shift_mem_potentialDomain")
The domain relations needed later are
$$`
 \mathcal R_t\subseteq\mathcal D_t,
 \qquad
 \mathcal P_t\subseteq\mathcal D_{t-1}\quad(1\le t),
 \qquad
 s\in\mathcal P_t\Longrightarrow s\pm1\in\mathcal D_t.
`
:::

:::proof "kt_domain_inclusions"
Unfold the three set definitions and reduce membership to inequalities for
absolute values.  The first implication is $`|s|\le t<t+1`.  For the second,
use `Nat.cast_sub` with $`1\le t` to rewrite
$`((t-1:\mathbb N):\mathbb R)+1=t`; then $`|s|\le t-1<t`.
For the shifted points, obtain $`-(t-1)\le s\le t-1` from `abs_le.mp` and
prove $`|s+1|<t+1` and $`|s-1|<t+1` with `abs_lt.mpr` and `linarith`.
Keeping the casts normalized before linear arithmetic avoids goals involving
truncated natural subtraction.
:::

:::lemma_ "kt_initial_potential" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_zero_zero")
The initial potential is exactly the endowment:
$$`
 F_0^{\mathrm{KT}}(0)=\eta.
`
:::

:::proof "kt_initial_potential"
Unfold `ktPotential`.  Both numerator factors are $`\Gamma(1/2)`, while the
denominator is $`\pi\Gamma(1)`.  Rewrite with `Real.Gamma_one_half_eq`,
`Real.Gamma_one`, `Real.sq_sqrt Real.pi_nonneg`, and `Real.pi_ne_zero`; the
remaining identity is field normalization.  It is useful to establish the
nonzero denominator explicitly before `field_simp`.
:::

:::lemma_ "kt_state_recursion_and_bounds" (uses := "kt_trace_indexing,kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.ktState_succ, ComparatorAdaptiveNetworkRegret.ktState_mem_reachableStateDomain, ComparatorAdaptiveNetworkRegret.ktState_bound")
The state satisfies
$$`
 S_{t+1}=S_t-z_t.
`
If $`|z_k|\le1` for every $`k<t`, then
$$`
 |S_t|\le t,
 \qquad S_t\in\mathcal R_t.
`
The two latter declarations expose the same estimate respectively as an
absolute-value inequality and as set membership.
:::

:::proof "kt_state_recursion_and_bounds"
For the recursion, unfold `ktState`, rewrite the finite sum by
`Finset.sum_range_succ`, and use ring identities for the outer negation.  For
the bound, the checked proof applies `Finset.abs_sum_le_sum_abs` directly and
then `Finset.sum_le_sum` with the feedback hypothesis.  `simp` evaluates the
sum of $`t` copies of $`1` as $`t`.  The membership theorem is exactly this
bound after unfolding `ktReachableStateDomain`, and `ktState_bound` reuses it.
:::

:::lemma_ "kt_gamma_shift_recurrences" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_shift_add_one, ComparatorAdaptiveNetworkRegret.ktPotential_shift_sub_one")
For $`1\le t`, $`\eta>0`, and $`s\in\mathcal P_t`, the Gamma recurrence gives
$$`
 F_t^{\mathrm{KT}}(s+1)=\frac{t+s}{t}F_{t-1}^{\mathrm{KT}}(s),
 \qquad
 F_t^{\mathrm{KT}}(s-1)=\frac{t-s}{t}F_{t-1}^{\mathrm{KT}}(s).
`
:::

:::proof "kt_gamma_shift_recurrences" (uses := "kt_domain_inclusions")
From $`|s|\le t-1` derive $`0<(t+s)/2` and $`0<(t-s)/2`.  In the first
identity, the shifted Gamma arguments are
$$`
 \frac{t+1+(s+1)}2=\frac{t+s}2+1,
 \qquad
 \frac{t+1-(s+1)}2=\frac{t-s}2;
`
the second identity advances the other Gamma factor.  Rewrite the advanced
factor with `Real.Gamma_add_one` and its positive, hence nonzero, argument.
Also rewrite $`\Gamma(t+1)=t\Gamma(t)` with the same lemma.  Normalize
`t - 1` using `Nat.sub_add_cancel`, `Nat.cast_sub`, and write
$`2^t=2\,2^{t-1}` using `pow_succ` after expressing $`t=(t-1)+1`.
The assumptions give `Nat.cast_ne_zero` for the denominator $`t`; after the
Gamma factors and $`\pi` are known nonzero, `field_simp` followed by `ring`
proves both formulas.  This proof uses the Gamma recurrence only at positive
arguments, never at a pole.
:::

:::lemma_ "kt_endpoint_sum_difference" (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_eq_half_sum, ComparatorAdaptiveNetworkRegret.ktPrediction_eq_half_difference")
The preceding potential and the current prediction are the endpoint half-sum
and half-difference:
$$`
 F_{t-1}^{\mathrm{KT}}(s)
 =\frac{F_t^{\mathrm{KT}}(s+1)+F_t^{\mathrm{KT}}(s-1)}2.
`
$$`
 h_t^{\mathrm{KT}}(s)
 =\frac{F_t^{\mathrm{KT}}(s+1)-F_t^{\mathrm{KT}}(s-1)}2.
`
:::

:::proof "kt_endpoint_sum_difference" (uses := "kt_gamma_shift_recurrences")
Substitute both identities from {bpref "kt_gamma_shift_recurrences"}[].  Their
coefficient sum is
$`((t+s)+(t-s))/t=2`, and their coefficient difference is
$`((t+s)-(t-s))/t=2s/t`.  Use $`t\ne0` from $`1\le t`, unfold
`ktPrediction` only for the difference identity, and close the rational
algebra with `field_simp` and `ring`.
:::

:::lemma_ "kt_potential_convex" (uses := "kt_potential_prediction,kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_convexOn")
For $`\eta>0`, the map $`s\mapsto F_t^{\mathrm{KT}}(s)` is convex on
$`\mathcal D_t`.
:::

:::proof "kt_potential_convex"
On $`\mathcal D_t`, both affine Gamma arguments
$`A(s)=(t+1+s)/2` and $`B(s)=(t+1-s)/2` are positive.  Use
`Real.convexOn_log_Gamma` from
`Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup`, composed with the two
affine maps, to show that
$$`
 s\longmapsto \log\Gamma(A(s))+\log\Gamma(B(s))
`
is convex.  The remaining factor
$`\eta2^t/(\pi\Gamma(t+1))` is positive by `Real.Gamma_pos_of_pos`, so its
log is only an additive constant.  Rewrite $`F_t^{\mathrm{KT}}` on the domain as
the exponential of this convex log expression, using `Real.exp_log` for each
positive factor.  Compose with `Real.convexOn_exp` and the monotonicity of
`Real.exp` to obtain convexity, then simplify back to `ktPotential`.
The checked proof carries this out with `convexOn_iff_forall_pos`, applying
`Real.convexOn_log_Gamma` separately to the two affine arguments.  It adds the
results, compares exponentials with `Real.exp_le_exp`, applies `convexOn_exp`,
and uses `ConvexOn.smul` for the nonnegative constant factor.  `Real.exp_log`
then rewrites the two positive Gamma factors back to `ktPotential`.
:::

:::lemma_ "kt_convex_interpolation_one_step" (lean := "ComparatorAdaptiveNetworkRegret.kt_one_step")
For $`1\le t`, $`s\in\mathcal P_t`, and $`z\in[-1,1]`,
$$`
 F_{t-1}^{\mathrm{KT}}(s)-z h_t^{\mathrm{KT}}(s)
 \ge F_t^{\mathrm{KT}}(s-z).
`
:::

:::proof "kt_convex_interpolation_one_step" (uses := "kt_domain_inclusions,kt_endpoint_sum_difference,kt_potential_convex")
Set $`\alpha=(1-z)/2` and $`\beta=(1+z)/2`.  Membership
$`z\in[-1,1]` gives $`0\le\alpha,\beta` and
$`\alpha+\beta=1`.  Direct algebra gives
$$`
 s-z=\alpha(s+1)+\beta(s-1).
`
Both endpoints lie in $`\mathcal D_t` by
{bpref "kt_domain_inclusions"}[the shift-domain lemma].  Apply the two-point
form `ConvexOn.2` of {bpref "kt_potential_convex"}[] to obtain
$$`
 F_t^{\mathrm{KT}}(s-z)\le\alpha F_t^{\mathrm{KT}}(s+1)+\beta F_t^{\mathrm{KT}}(s-1).
`
Expand the right side as
$`(F_t^{\mathrm{KT}}(s+1)+F_t^{\mathrm{KT}}(s-1))/2-z(F_t^{\mathrm{KT}}(s+1)-F_t^{\mathrm{KT}}(s-1))/2`, then rewrite the two
halves with {bpref "kt_endpoint_sum_difference"}[the half-sum and
half-difference identities].  All coefficient side conditions and the final
identity are linear arithmetic plus `ring`.
:::

:::theorem "kt_potential_telescope" (uses := "kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.kt_telescope")
For a length-$`T` feedback prefix with $`|z_t|\le1`, the KT actions obey
$$`
 \sum_{t<T}z_t a_t
 \le \eta-F_T^{\mathrm{KT}}(S_T).
`
:::

:::proof "kt_potential_telescope" (uses := "kt_initial_potential,kt_state_recursion_and_bounds,kt_convex_interpolation_one_step")
At Lean index $`t`, invoke {bpref "kt_convex_interpolation_one_step"}[] with
paper round $`t+1`, state $`s=S_t`, and feedback $`z=z_t`.  The state bound
$`|S_t|\le t` is exactly membership in $`\mathcal P_{t+1}` after `norm_num`
normalizes $`((t+1):\mathbb R)-1`.  Unfold `ktAction` and rewrite
$`S_{t+1}=S_t-z_t` to obtain
$$`
 z_t a_t\le F_t^{\mathrm{KT}}(S_t)-F_{t+1}^{\mathrm{KT}}(S_{t+1}).
`
The Lean proof inducts on $`T`, uses `Finset.sum_range_succ`, the last one-step
inequality, and `nlinarith`; the
induction hypothesis receives the restricted feedback bound by transitivity
of `<`.  The base case simplifies $`S_0=0` and uses
{bpref "kt_initial_potential"}[].
:::

:::lemma_ "kt_restricted_fenchel_young" (uses := "kt_restricted_conjugate") (lean := "ComparatorAdaptiveNetworkRegret.kt_fenchel_young_reachable")
For every reachable $`s\in\mathcal R_T`,
$$`
 vs-F_T^{\mathrm{KT}}(s)
 \le {F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v).
`
:::

:::proof "kt_restricted_fenchel_young" (uses := "kt_domain_inclusions")
The left side is a member of the image whose supremum defines `ktConjugate`,
so the final order step is `le_csSup`.  For boundedness, the checked proof
first proves $`F_T^{\mathrm{KT}}(r)>0` on $`\mathcal R_T`: the domain inclusion
makes both Gamma arguments positive, and `positivity` uses
`Real.Gamma_pos_of_pos`.  Hence
$$`
 vr-F_T^{\mathrm{KT}}(r)\le vr\le |v|\,|r|\le |v|T.
`
This explicit upper bound supplies `BddAbove` without continuity or
compactness.  The image witness is `\langle s,hs,rfl\rangle`.
:::

:::theorem "kt_local_regret_range" (lean := "ComparatorAdaptiveNetworkRegret.kt_local_regret_range")
For every scalar comparator $`v`,
$$`
 \sum_{t<T}z_t(a_t-v)
 \le \eta+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v).
`
:::

:::proof "kt_local_regret_range" (uses := "kt_potential_telescope,kt_restricted_fenchel_young,kt_state_recursion_and_bounds")
Distribute the finite sum and use
$`S_T=-\sum_{t<T}z_t` to rewrite
$$`
 \sum_{t<T}z_t(a_t-v)
 =\sum_{t<T}z_ta_t+vS_T.
`
Apply {bpref "kt_potential_telescope"}[] to the first term.  The state is in
$`\mathcal R_T` by {bpref "kt_state_recursion_and_bounds"}[], so
{bpref "kt_restricted_fenchel_young"}[] bounds the remaining expression
$`vS_T-F_T^{\mathrm{KT}}(S_T)`.  In Lean, expose the algebra with
`Finset.sum_sub_distrib`, `Finset.sum_mul`, and the definition of `ktState`,
then finish the two inequalities with `linarith`.
:::

:::theorem "kt_local_regret_certificate" (uses := "realized_regret_bound,kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.kt_local_regret")
For feedback $`z:\operatorname{Fin}T\to\mathbb R` in $`[-1,1]`, the finite
KT trace has realized envelope
$$`
 \mathcal R_T(v)=\eta+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v).
`
Equivalently, this action/feedback pair satisfies the project's
`RealizedRegretBound` predicate for every comparator $`v`.
:::

:::proof "kt_local_regret_certificate" (uses := "kt_local_regret_range")
Instantiate {bpref "kt_local_regret_range"}[] with `extendFinFeedback feedback`.
For an index below $`T`, simplify the dependent `if` in the extension and use
the `Fin T` feedback bound.  Convert the sum over `Fin T` to the range sum
with `Fin.sum_univ_eq_sum_range`; `Fin.ext` and simplification identify each
extended feedback and action term.  Unfold only `RealizedRegretBound` at the
end, so the proof remains a conversion of indexing APIs rather than a second
regret argument.
:::

:::definition "kt_explicit_envelope" (uses := "kt_restricted_conjugate") (lean := "ComparatorAdaptiveNetworkRegret.ktEnvelope")
For $`T\ge1` the explicit comparator envelope is
$$`
 \mathcal K_T(\eta,v)
 =|v|\sqrt{T\log\!\left(1+\frac{24T^2v^2}{\eta^2}\right)}
 +\eta\left(1-\frac1{e\sqrt{\pi T}}\right).
`
The definition is total in Lean, while its theorem interface carries
$`1\le T` and $`0<\eta`.
:::

:::lemma_ "kt_gaussian_lower_and_conjugate" (uses := "kt_domains,kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_gaussian_lower_bound, ComparatorAdaptiveNetworkRegret.expQuadratic_fenchel_pointwise_bound")
For $`T\ge1`, $`\eta>0`, and $`|s|\le T`, set
$$`
 b_T=\frac{\eta}{e\sqrt{\pi T}}.
`
Then
$$`
 b_T\exp\!\left(\frac{s^2}{2T}\right)
 \le F_T^{\mathrm{KT}}(s).
`
The elementary exponential-conjugate estimate used with it is, for
$`\alpha,b>0`,
$$`
 yx-b\exp\!\left(\frac{x^2}{2\alpha}\right)
 \le |y|\sqrt{\alpha\log(1+\alpha y^2/b^2)}-b.
`
:::

:::proof "kt_gaussian_lower_and_conjugate"
For the KT lower bound, the checked development proves a symmetric log-Gamma
estimate directly from `Real.BohrMollerup.logGammaSeq`.  For each summand it
uses `Real.one_sub_inv_le_log_of_pos` to show
$$`
 \frac{x^2}{(a+m)^2}\le
 2\log(a+m)-\log(a+x+m)-\log(a-x+m),
`
sums this inequality, and compares it with a telescoping reciprocal sum.
`Real.BohrMollerup.tendsto_log_gamma` and
`le_of_tendsto_of_tendsto` give the limiting quadratic log-Gamma bound.
Applied with $`a=(T+1)/2,x=s/2`, it controls the potential relative to
$`F_T^{\mathrm{KT}}(0)`.  A strong induction using the exact two-step recurrence for
$`F_T^{\mathrm{KT}}(0)` proves $`\eta/(2\sqrt T)\le F_T^{\mathrm{KT}}(0)`.  The reachable-state bound
$`s^2\le T^2` and elementary estimates involving $`e` and $`\pi` convert the
exponent and central constant into the stated
$`\eta/(e\sqrt{\pi T})` lower bound.

For the exponential-conjugate estimate, normalize with
$`w=\sqrt\alpha\,|y|/b` and $`q=|x|/\sqrt\alpha`.  Put
$`r=\sqrt{\log(1+w^2)}` and $`E=\exp(r^2/2)`.  The proof derives
$`w\le Er` from `Real.le_log_one_add_of_nonneg`.  If $`q\le r`, use
$`1\le\exp(q^2/2)`; otherwise set $`d=(q^2-r^2)/2`, use
`Real.add_one_le_exp d`, and prove
$`1+w(q-r)\le\exp(q^2/2)`.  Scaling this normalized inequality by $`b>0`
and rewriting `Real.sqrt_mul` yields the displayed estimate, with no optimizer
or Lambert-W function.
:::

:::lemma_ "kt_pointwise_envelope_bound" (uses := "kt_domains,kt_potential_prediction,kt_explicit_envelope") (lean := "ComparatorAdaptiveNetworkRegret.kt_pointwise_envelope_bound")
For $`1\le T`, $`\eta>0`, and every reachable state $`|s|\le T`,
$$`
 vs-F_T^{\mathrm{KT}}(s)\le \mathcal K_T(\eta,v)-\eta.
`
This is the exact pointwise form of Corollary 5 of the cited coin-betting
reference, after matching the paper's endowment and sign conventions.  It is
made a separate Lean declaration because the numerical constant $`24` is an
analytic fact about the KT potential, not a consequence of supremum APIs.
:::

:::proof "kt_pointwise_envelope_bound" (uses := "kt_gaussian_lower_and_conjugate")
Apply {bpref "kt_gaussian_lower_and_conjugate"}[the potential lower bound]
and negate it inside $`vs-F_T^{\mathrm{KT}}(s)`.  Apply the exponential-conjugate estimate
with $`\alpha=T` and
$`b=\eta/(e\sqrt{\pi T})`; `hT` and `hη` prove both parameters positive.
Its logarithm contains
$$`
 \frac{T v^2}{b^2}=\frac{e^2\pi T^2v^2}{\eta^2}.
`
Prove once that $`e^2\pi<24` from `Real.exp_one_lt_d9` and
`Real.pi_lt_d2` followed by `nlinarith` (the cited proof deliberately rounds
this constant upward), then multiply by the nonnegative factor
$`T^2v^2/\eta^2`, and use monotonicity of `Real.log` and `Real.sqrt` to replace
the coefficient by $`24`.  Finally unfold `ktEnvelope`; its constant term
satisfies $`\eta(1-1/(e\sqrt{\pi T}))-\eta=-b`.  `ring_nf` closes after all
denominators have recorded positivity.  No optimizer or clipping remains in
this wrapper lemma.
:::

:::lemma_ "kt_explicit_conjugate_bound" (uses := "kt_restricted_conjugate,kt_explicit_envelope") (lean := "ComparatorAdaptiveNetworkRegret.kt_conjugate_bound")
If $`1\le T` and $`\eta>0`, then
$$`
 \eta+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v)
 \le\mathcal K_T(\eta,v).
`
:::

:::proof "kt_explicit_conjugate_bound" (uses := "kt_pointwise_envelope_bound,kt_restricted_conjugate")
Apply {bpref "kt_pointwise_envelope_bound"}[the pointwise estimate].  Unfold
`ktConjugate`, prove the objective image is nonempty using $`s=0`, and apply
`csSup_le` to the pointwise upper bound.  The same bound also proves
`BddAbove` for the image, so no global property of the totalized potential is
required.  Rearrange the resulting inequality with `linarith`.
The premise $`T\ge1` is semantically essential even though Lean makes division
and square root total: it supplies $`0<(T:\mathbb R)`, hence positive
$`\sqrt{\pi T}` and all denominators, and it matches the domain of the cited
finite-horizon estimate.  At $`T=0`, the displayed paper expression contains
$`1/\sqrt{\pi T}` and is outside this theorem's interface.  The checked proof
does not compare two suprema: `csSup_le` applies the formalized pointwise
estimate directly to every member of the restricted objective image.
:::

:::lemma_ "kt_endowment_linearity" (uses := "kt_potential_prediction,kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_endowment_linear, ComparatorAdaptiveNetworkRegret.ktPrediction_endowment_linear, ComparatorAdaptiveNetworkRegret.ktAction_endowment_linear")
Let $`\widehat F_t^{\mathrm{KT}}`, $`\widehat h_t^{\mathrm{KT}}`, and
$`\widehat a_t` denote the unit-endowment versions.
For a fixed state and feedback history, endowment $`\eta` gives
$$`
 F_t^{\mathrm{KT}}(s)=\eta \widehat F_t^{\mathrm{KT}}(s),\qquad
 h_t^{\mathrm{KT}}(s)=\eta \widehat h_t^{\mathrm{KT}}(s),\qquad
 a_t=\eta\widehat a_t.
`
:::

:::proof "kt_endowment_linearity"
The potential identity follows by unfolding `ktPotential`: $`\eta` is its
only endowment-dependent factor, so `ring` suffices without any positivity or
domain hypothesis.  Unfold `ktPrediction`, rewrite the potential identity,
and reassociate multiplication for the second claim.  Unfold `ktAction` and
apply the prediction identity for the third.  Proving these in this order
keeps Gamma entirely opaque.
:::

:::lemma_ "kt_conjugate_endowment_scaling" (uses := "kt_restricted_conjugate") (lean := "ComparatorAdaptiveNetworkRegret.ktConjugate_endowment_scaling")
For $`\eta>0`, the restricted conjugate has the perspective identity, with
$`\widehat F_T^{\mathrm{KT}}` denoting the unit-endowment potential:
$$`
 {F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v)
 =\eta{\widehat F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v/\eta).
`
:::

:::proof "kt_conjugate_endowment_scaling" (uses := "kt_endowment_linearity,kt_restricted_fenchel_young")
For every $`s\in\mathcal R_T`, use
{bpref "kt_endowment_linearity"}[] and $`\eta\ne0` to show
$$`
 vs-F_T^{\mathrm{KT}}(s)
 =\eta\bigl((v/\eta)s-\widehat F_T^{\mathrm{KT}}(s)\bigr).
`
Thus the defining image is the positive scalar image of the unit-endowment
objective.  As in {bpref "kt_restricted_fenchel_young"}[the Fenchel proof],
positivity of the potential gives an explicit $`|v|T` upper bound, while
$`s=0` proves both images nonempty.  The checked proof establishes the two
inequalities separately: `csSup_le` reduces each supremum to a pointwise
claim, `le_csSup` bounds the corresponding image member, and
`mul_le_mul_of_nonneg_left` or `le_div_iff₀` transports the inequality
through $`\eta>0`.
:::

:::definition "proportional_endowment" (uses := "finite_average") (lean := "ComparatorAdaptiveNetworkRegret.proportionalEndowment")
For positive node scales $`\lambda_i` and target average endowment
$`\varepsilon`, assign
$$`
 \varepsilon_i
 =\varepsilon\frac{\lambda_i}{\operatorname{avg}_j\lambda_j}.
`
:::

:::lemma_ "proportional_endowment_identities" (uses := "proportional_endowment") (lean := "ComparatorAdaptiveNetworkRegret.average_proportionalEndowment, ComparatorAdaptiveNetworkRegret.proportionalEndowment_scale_ratio, ComparatorAdaptiveNetworkRegret.proportionalEndowment_scaled_prediction")
If the node type is nonempty and the relevant denominators are nonzero, then
$$`
 \operatorname{avg}_i\varepsilon_i=\varepsilon.
`
If moreover $`\varepsilon>0` and every $`\lambda_i>0`, then for each node
$$`
 \frac{\lambda_i}{\varepsilon_i}
 =\frac{\bar\lambda}{\varepsilon},
 \qquad
 \frac{h_t^{\mathrm{KT}}(s)}{\lambda_i}
 =\frac{\varepsilon}{\bar\lambda}\widehat h_t^{\mathrm{KT}}(s),
 \qquad
 \bar\lambda=\operatorname{avg}_j\lambda_j.
`
Here $`h_t^{\mathrm{KT}}` uses endowment $`\varepsilon_i`, and
$`\widehat h_t^{\mathrm{KT}}` uses unit endowment.
:::

:::proof "proportional_endowment_identities" (uses := "kt_endowment_linearity")
Unfold `average`, `proportionalEndowment`, and `nodeCount`.  Pull the constants
through the finite sum with `Finset.mul_sum` and `Finset.sum_div`; the sum of
the scales is $`N\bar\lambda` by the definition of average.  Nonemptiness gives
`Fintype.card_pos`, hence a nonzero real cast of $`N`, and the assumed
$`\bar\lambda\ne0` permits `field_simp`, proving the average identity.
Under positive scales, their finite average is positive: apply
`Finset.sum_pos` to `Finset.univ` (nonempty by the `Nonempty` instance), then
divide by the positive cast of $`N`.  Therefore every factor in
$`\varepsilon_i` is nonzero.  Unfold and use `field_simp` for the ratio
identity.  Finally rewrite the prediction by
{bpref "kt_endowment_linearity"}[], substitute the definition of
$`\varepsilon_i`, and cancel the positive scale.  No Gamma or state argument
is involved in any of these identities.
:::

:::definition "average_kt_envelope" (uses := "kt_explicit_envelope,proportional_endowment") (lean := "ComparatorAdaptiveNetworkRegret.averageKTEnvelope")
For a common network comparator $`u`, define the average nodewise explicit
envelope
$$`
 \overline{\mathcal K}_T(\varepsilon,\lambda,u)
 =\operatorname{avg}_i
   \mathcal K_T(\varepsilon_i,\lambda_i u).
`
:::

:::lemma_ "average_kt_envelope_identity" (uses := "average_kt_envelope") (lean := "ComparatorAdaptiveNetworkRegret.averageKTEnvelope_eq")
For positive $`\varepsilon` and positive scales,
$$`
 \overline{\mathcal K}_T(\varepsilon,\lambda,u)
 =\mathcal K_T(\varepsilon,\bar\lambda u).
`
:::

:::proof "average_kt_envelope_identity" (uses := "proportional_endowment_identities")
For every node, {bpref "proportional_endowment_identities"}[] gives
$`\lambda_i/\varepsilon_i=\bar\lambda/\varepsilon`.  After squaring, the
logarithm in `ktEnvelope` is therefore independent of $`i`.  Positivity also
gives
$`|\lambda_i u|=\lambda_i|u|` and
$`|\bar\lambda u|=\bar\lambda|u|`.  Pull the common square-root factor out of
the average and replace $`\operatorname{avg}_i\lambda_i` by
$`\bar\lambda`.  The additive term is affine in $`\varepsilon_i`, so use
$`\operatorname{avg}_i\varepsilon_i=\varepsilon`.  In Lean, first prove the
pointwise equality of logarithm arguments with `field_simp`/`ring`; then use
`Finset.sum_congr`, `Finset.sum_mul`, and the two average identities.  This
keeps `Real.sqrt` and `Real.log` opaque during finite-sum algebra.
:::

:::lemma_ "average_kt_conjugate_envelope" (lean := "ComparatorAdaptiveNetworkRegret.average_kt_envelope")
For $`1\le T`, positive average endowment, and positive scales,
$$`
 \operatorname{avg}_i\left[
   \varepsilon_i+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(\lambda_i u)
 \right]
 \le \mathcal K_T(\varepsilon,\bar\lambda u).
`
:::

:::proof "average_kt_conjugate_envelope" (uses := "kt_explicit_conjugate_bound,average_kt_envelope_identity")
First obtain $`\varepsilon_i>0` from positivity of $`\varepsilon`,
$`\lambda_i`, and their average.  Apply
{bpref "kt_explicit_conjugate_bound"}[] at each node with comparator
$`\lambda_i u`; `Finset.sum_le_sum` preserves the inequalities under the
finite average because the node count is positive.  Fold the resulting right
side into `averageKTEnvelope`, then rewrite it with
{bpref "average_kt_envelope_identity"}[the exact averaging identity].
:::

:::lemma_ "kt_scale_and_endowment_positivity" (uses := "local_scale,proportional_endowment") (lean := "ComparatorAdaptiveNetworkRegret.localScale_pos, ComparatorAdaptiveNetworkRegret.averageLocalScale_pos, ComparatorAdaptiveNetworkRegret.proportionalEndowment_pos")
If $`G>0` and edge weights are nonnegative, then
$$`
 0<\lambda_i=G(1+\kappa_i),
 \qquad 0<\bar\lambda.
`
Consequently $`\varepsilon>0` implies $`\varepsilon_i>0` for every node.
:::

:::proof "kt_scale_and_endowment_positivity"
Expand `incidentLoad`.  Its cast-of-cardinality factor and every edge weight
are nonnegative, so `Finset.sum_nonneg` and `mul_nonneg` give
$`0\le\kappa_i`; hence $`0<1+\kappa_i` and `mul_pos` proves local scale
positivity.  For a nonempty node type, sum these strict inequalities with
`Finset.sum_pos` and divide by the positive real cast of `Fintype.card Node` to
obtain positivity of `averageLocalScale`.  Finally unfold
`proportionalEndowment` and apply `mul_pos` followed by `div_pos`.
:::

:::definition "wealth_kt_trace" (uses := "kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.ktWealth, ComparatorAdaptiveNetworkRegret.ktWealthAction, ComparatorAdaptiveNetworkRegret.ktWealth_succ, ComparatorAdaptiveNetworkRegret.IsWealthKTTrace")
The wealth-based variant starts from $`W_0=\eta` and uses
$$`
 a_{t+1}=\frac{S_t}{t+1}W_t,
 \qquad W_{t+1}=W_t-z_{t+1}a_{t+1}.
`
`ktWealth` implements the equivalent multiplicative update
$`W_{t+1}=W_t(1-z_{t+1}S_t/(t+1))`. The theorem `ktWealth_succ` checks
the additive wealth update in the manuscript. `IsWealthKTTrace` identifies
the finite action trace with these predictions.
:::

:::theorem "wealth_kt_potential_certificate" (uses := "wealth_kt_trace,kt_convex_interpolation_one_step,kt_state_recursion_and_bounds") (lean := "ComparatorAdaptiveNetworkRegret.ktWealth_potential_lower_bound, ComparatorAdaptiveNetworkRegret.ktWealth_telescope")
For unit-bounded feedback and $`\eta>0`,
$$`
 W_T\ge F_T^{\mathrm{KT}}(S_T),
 \qquad \sum_{t=1}^T z_t a_t=\eta-W_T.
`
:::

:::proof "wealth_kt_potential_certificate" (uses := "kt_convex_interpolation_one_step,kt_initial_potential,kt_state_recursion_and_bounds")
Induct on the horizon. Since $`|S_t|\le t` and $`|z_{t+1}|\le1`, the
wealth multiplier $`1-z_{t+1}S_t/(t+1)` is nonnegative. Multiply the
induction hypothesis by that factor, and apply the one-step potential
inequality to conclude $`W_{t+1}\ge F_{t+1}^{\mathrm{KT}}(S_{t+1})`.
The second equality telescopes the additive wealth recursion exactly.
:::

:::theorem "wealth_kt_local_regret" (uses := "wealth_kt_potential_certificate,kt_restricted_fenchel_young,realized_regret_bound") (lean := "ComparatorAdaptiveNetworkRegret.kt_wealth_local_regret_range, ComparatorAdaptiveNetworkRegret.kt_wealth_local_regret")
Wealth-based KT has the same regret certificate as potential-based KT:
$$`
 \sum_{t=1}^T z_t(a_t-v)
 \le\eta+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v).
`
:::

:::proof "wealth_kt_local_regret" (uses := "wealth_kt_potential_certificate,kt_restricted_fenchel_young")
Write the regret as $`\eta-W_T+vS_T`. Bound wealth below by the potential,
then apply restricted Fenchel--Young at the reachable terminal state.
The finite form uses `extendFinFeedback` and packages this estimate in
`RealizedRegretBound`.
:::

:::definition "corrected_kt_trace" (uses := "normalized_augmented_feedback,played_action,kt_trace_indexing,proportional_endowment,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.IsLocallyScaledKTTrace")
For a completed network trace, node $`i` receives feedback
$$`
 z_{i,t}
 =\operatorname{normalizedFeedback}
   \bigl(G,\beta,x_t,g_t,i\bigr),
 \qquad x_{i,t}=a_{i,t}/\lambda_i.
`
`IsLocallyScaledKTTrace` says that its private actions form a KT trace with
endowment $`\varepsilon_i=\varepsilon\lambda_i/\bar\lambda` and precisely
this feedback.  Because the action at round $`t` reads only feedback indices
below $`t`, this completed-trace predicate is a causal algorithm
specification, not an anticipatory assumption.
:::

:::theorem "locally_scaled_kt_network_regret" (uses := "corrected_kt_trace,network_regret") (lean := "ComparatorAdaptiveNetworkRegret.locally_scaled_kt_network_regret")
Let $`\beta` be supported on the communication graph and satisfy the cut
constraints, let all local losses have uniformly $`G`-bounded subgradients,
and suppose the oracle supplies valid subgradients at the played actions.  If
$`G>0`, $`\varepsilon>0`, $`1\le T`, and the private traces satisfy the
locally scaled KT specification, then for every common comparator $`u`,
$$`
 R_T^{\mathrm{net}}(u)
 \le
 \bar\lambda_\beta|u|
 \sqrt{T\log\!\left(
   1+\frac{24T^2\bar\lambda_\beta^2u^2}{\varepsilon^2}
 \right)}
 +\varepsilon\left(1-\frac1{e\sqrt{\pi T}}\right),
`
Lean writes this as `ktEnvelope T ε (correction.averageScale * u)`,
where `correction.averageScale` is $`\bar\lambda_\beta`.  The KT
trace depends on neither $`T` nor $`u`; those parameters occur only in this
finite-horizon certificate.
:::

:::proof "locally_scaled_kt_network_regret" (uses := "kt_scale_and_endowment_positivity,normalized_feedback_bounded,kt_local_regret_certificate,black_box_transfer,average_kt_conjugate_envelope")
For each node, {bpref "kt_scale_and_endowment_positivity"}[] makes its local
scale, the average scale, and proportional endowment positive.  The oracle
bound extracted from `UniformlyBoundedSubgradients` and
{bpref "normalized_feedback_bounded"}[] show $`|z_{i,t}|\le1`.  Rewrite the
node's assumed `IsKTTrace` pointwise, then apply
{bpref "kt_local_regret_certificate"}[] to obtain the realized base bound
$$`
 v\longmapsto
 \varepsilon_i+{F_T^{\mathrm{KT}}}^*_{\mathcal R_T}(v).
`
Pass these certificates to {bpref "black_box_transfer"}[] at comparator
$`v=\lambda_i u`.  This yields their node average.  Apply
{bpref "average_kt_conjugate_envelope"}[] and unfold `ktEnvelope` to obtain the
displayed expression.
The Lean proof uses `correction.feedback_bounded` for the unit-feedback
premise and the KT trace equality for the actions. The transfer theorem then
reduces the result directly to `average_kt_envelope`. The game's loss
assumptions and the correction's graph assumptions are carried by their types.
:::

:::corollary "locally_scaled_wealth_kt_network_regret" (uses := "wealth_kt_local_regret,proportional_endowment,black_box_transfer,average_kt_conjugate_envelope") (lean := "ComparatorAdaptiveNetworkRegret.IsLocallyScaledWealthKTTrace, ComparatorAdaptiveNetworkRegret.locally_scaled_wealth_kt_network_regret")
Run the local wrapper with wealth-based KT and the same proportional
endowments. Its network regret satisfies the same explicit bound:
$$`
 R_T^{\mathrm{net}}(u)
 \le\mathcal K_T(\varepsilon,\bar\lambda_\beta u).
`
`IsLocallyScaledWealthKTTrace` records this choice of private learner.
:::

:::proof "locally_scaled_wealth_kt_network_regret" (uses := "wealth_kt_local_regret,normalized_feedback_bounded,black_box_transfer,average_kt_conjugate_envelope")
The corrected feedback lies in $`[-1,1]`. Apply the wealth-based local
certificate at each node and transfer it to network regret. Proportional
endowments give the same average conjugate bound as for the potential-based
variant.
:::

:::corollary "corrected_kt_zero_comparator" (uses := "locally_scaled_kt_network_regret") (lean := "ComparatorAdaptiveNetworkRegret.locally_scaled_kt_zero_comparator_lt_endowment")
Under the same hypotheses, the fixed comparator $`u=0` satisfies
$$`
 R_T^{\mathrm{net}}(0)<\varepsilon
 \qquad(T\ge1).
`
This gives the bound for the corrected learner at the comparator used in the
two-node experiments.
:::

:::proof "corrected_kt_zero_comparator" (uses := "locally_scaled_kt_network_regret")
Specialize {bpref "locally_scaled_kt_network_regret"}[] to $`u=0`.  The
comparator term vanishes before the square root, leaving
$$`
 R_T^{\mathrm{net}}(0)
 \le \varepsilon\left(1-\frac1{e\sqrt{\pi T}}\right).
`
From $`T\ge1`, `Real.pi_pos`, `Real.exp_pos 1`, and `Real.sqrt_pos.2`, prove
$`0<1/(e\sqrt{\pi T})`.  Use `mul_pos hε` on this reciprocal to name
$`0<\varepsilon/(e\sqrt{\pi T})`; only then use `nlinarith` to make the
right side strictly smaller than $`\varepsilon`.  In Lean, `norm_num` first reduces every
occurrence of the zero comparator, including $`|0|`, $`0^2`, and the leading
product.
:::
