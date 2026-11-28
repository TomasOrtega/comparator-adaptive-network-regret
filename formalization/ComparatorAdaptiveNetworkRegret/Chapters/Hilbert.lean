import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Hilbert

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Hilbert-Space Extension" =>

The scalar reduction extends to every real Hilbert space.  The graph
certificate remains scalar; absolute differences become norms, scalar
subgradients become supporting vectors, and the real sign becomes the unit
direction of an edge difference. The transfer follows Section
`sec:extensions`; the radial KT proofs below also cover the wealth-based
variant used in the experiments.

:::definition "hilbert_disagreement_and_tv" (uses := "edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.hilbertDisagreement, ComparatorAdaptiveNetworkRegret.weightedHilbertTV")
For $`x_i\in\mathcal H`, define
$$`
 D_N^{\mathcal H}(x)=\frac1{N^2}\sum_{i,j}\|x_i-x_j\|,
 \qquad
 \operatorname{TV}^{\mathcal H}_\beta(x)
 =\frac12\sum_{i,j}\beta_{ij}\|x_i-x_j\|.
`
The finite-node and symmetric-weight conventions are unchanged.
:::

:::definition "hilbert_subgradient" (uses := "subgradient_predicate") (lean := "ComparatorAdaptiveNetworkRegret.IsHilbertSubgradientAt, ComparatorAdaptiveNetworkRegret.UniformlyBoundedHilbertSubgradients")
A vector $`g\in\mathcal H` supports $`\ell:\mathcal H\to\mathbb R` at $`x`
when
$$`
 \ell(x)+\langle g,y-x\rangle\le\ell(y)
 \qquad(y\in\mathcal H).
`
The uniform assumption requires convexity on all of $`\mathcal H`, at least
one supporting vector at every point, and $`\|g\|\le G` for every such
vector.  The existence clause is explicit: unlike in one dimension, finite
everywhere convexity alone need not provide a continuous,
Riesz-representable subgradient in an arbitrary infinite-dimensional Hilbert
space.
:::

:::lemma_ "hilbert_bounded_subgradients_lipschitz" (uses := "hilbert_subgradient") (lean := "ComparatorAdaptiveNetworkRegret.hilbertSubgradientBound_implies_lipschitz")
Uniformly bounded Hilbert subgradients imply
$$`
 |\ell(x)-\ell(y)|\le G\|x-y\|.
`
:::

:::proof "hilbert_bounded_subgradients_lipschitz"
Choose a supporting vector $`g_x` at $`x` from the explicit existence field.
The supporting inequality and Cauchy--Schwarz give
$$`
 \ell(x)-\ell(y)
 \le\langle g_x,x-y\rangle
 \le |\langle g_x,x-y\rangle|
 \le\|g_x\|\,\|x-y\|
 \le G\|x-y\|.
`
Exchange $`x,y` for the reverse inequality and close with `abs_le`.  The main
Mathlib lemmas are `le_abs_self`, `abs_real_inner_le_norm`, and
`mul_le_mul_of_nonneg_right`.  In finite-dimensional specializations Mathlib
can derive the existence field from ordinary finite convexity, but the
general Hilbert theorem deliberately does not rely on that implication.
:::

:::lemma_ "finite_projection_norm_comparison" (lean := "ComparatorAdaptiveNetworkRegret.finite_inner_projection_sum_comparison")
Let $`v_k` be a finite family in a real Hilbert space and let $`a_k,b_k` be
real coefficients.  If
$$`
 \sum_k a_k|\langle z,v_k\rangle|
 \le \sum_k b_k|\langle z,v_k\rangle|
 \qquad\text{for every }z,
`
then $`\sum_k a_k\|v_k\|\le\sum_k b_k\|v_k\|`.
No sign assumption on the coefficients is needed.
:::

:::proof "finite_projection_norm_comparison"
Let $`V=\operatorname{span}_{\mathbb R}\{v_k:k\}`.  It is finite-dimensional
by `FiniteDimensional.span_of_finite`; regard every $`v_k` as an element of
this subtype and equip it with its Borel measurable space.  Integrate the
assumed pointwise inequality over `ProbabilityTheory.stdGaussian V`.

Set
$$`
 c=\int_{\mathbb R}|x|\,d\operatorname{gaussianReal}(0,1).
`
The code proves $`c>0` with `integral_pos_iff_support_of_nonneg`: absolute value
is integrable under the real Gaussian, its support is $`\{0\}^{\mathsf c}`,
and Gaussian measures have no atom at zero.  For $`v\in V`, the map of
`stdGaussian V` by `innerSL ℝ v` is the centered real Gaussian with variance
$`\|v\|^2`, by `IsGaussian.map_eq_gaussianReal` and
`variance_dual_stdGaussian`.  The same Gaussian is the pushforward of
`gaussianReal 0 1` by $`x\mapsto\|v\|x`.  Two applications of `integral_map`
therefore give the exact identity
$$`
 \int_V |\langle z,v\rangle|\,d\gamma(z)=\|v\|c.
`
Each summand is integrable by `IsGaussian.integrable_dual`.  Apply
`integral_mono`, move the finite sums through the integral with
`integral_finset_sum`, rewrite each term by the identity, and cancel the
strictly positive common factor $`c`.  No Gaussian measure on the ambient
possibly infinite-dimensional Hilbert space is constructed.
:::

:::theorem "hilbert_cut_domination" (uses := "hilbert_disagreement_and_tv") (lean := "ComparatorAdaptiveNetworkRegret.admissible_dominates_hilbertDisagreement")
On a nonempty finite node type, every scalar-admissible weight system satisfies
$$`
 D_N^{\mathcal H}(x)\le
 \operatorname{TV}^{\mathcal H}_\beta(x)
`
for every finite profile in every real Hilbert space.
:::

:::proof "hilbert_cut_domination" (uses := "finite_projection_norm_comparison,cut_characterization")
Index {bpref "finite_projection_norm_comparison"}[the projection lifting
lemma] by ordered pairs $`(i,j)`, with
$`v_{ij}=x_i-x_j`, left coefficient $`N^{-2}`, and right coefficient
$`\beta_{ij}/2`.  For fixed $`z`, apply the scalar
{bpref "cut_characterization"}[cut characterization] to the projected profile
$`i\mapsto\langle z,x_i\rangle`:
$$`
 \frac1{N^2}\sum_{i,j}
 |\langle z,x_i-x_j\rangle|
 \le\frac12\sum_{i,j}\beta_{ij}
 |\langle z,x_i-x_j\rangle|.
`
Rewrite
$`\langle z,x_i-x_j\rangle=\langle z,x_i\rangle-\langle z,x_j\rangle`
with `inner_sub_right`, so this is exactly the projection premise.  The
lifting lemma yields the two norm sums; unfold
`hilbertDisagreement` and `weightedHilbertTV` to finish.  Handle the scalar
normalization using the existing `[Nonempty Node]` assumption and
`Fintype.card_pos`.
:::

:::definition "hilbert_regret_interfaces" (uses := "online_learning_game,edge_corrected_play,hilbert_disagreement_and_tv,realized_regret_bound,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.OnlineLearningGame.HilbertPlay, ComparatorAdaptiveNetworkRegret.OnlineLearningGame.HilbertPlay.regret, ComparatorAdaptiveNetworkRegret.EdgeCorrection.hilbertAction, ComparatorAdaptiveNetworkRegret.EdgeCorrection.hilbertFeedback, ComparatorAdaptiveNetworkRegret.EdgeCorrection.HasHilbertRegretBounds, ComparatorAdaptiveNetworkRegret.RealizedHilbertRegretBound")
The one-round and cumulative Hilbert regrets replace scalar predictions by
vectors but retain the same ordered-pair and finite-time averages.  A local
base learner is certified by
$$`
 \sum_t\langle z_t,a_t-v\rangle\le \mathcal R(v)
 \qquad(v\in\mathcal H).
`
The wrapper plays $`x_i=\lambda_i^{-1}a_i` and feeds the base learner
$`z_i=\lambda_i^{-1}(g_i+c_i)`.
:::

:::definition "edge_unit_direction" (lean := "ComparatorAdaptiveNetworkRegret.edgeUnit, ComparatorAdaptiveNetworkRegret.norm_edgeUnit_le_one, ComparatorAdaptiveNetworkRegret.edgeUnit_neg, ComparatorAdaptiveNetworkRegret.inner_edgeUnit_self")
Set
$$`
 \sigma(v)=\begin{cases}v/\|v\|,&v\ne0,\\0,&v=0.\end{cases}
`
Then $`\|\sigma(v)\|\le1`, $`\sigma(-v)=-\sigma(v)`, and
$`\langle\sigma(v),v\rangle=\|v\|`.  These three helper lemmas are the exact
vector replacements for boundedness, oddness, and
$`\operatorname{sgn}(r)r=|r|`.
:::

:::definition "hilbert_correction" (uses := "edge_unit_direction,edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.hilbertCorrection")
Define
$$`
 c_i(x)=GN\sum_j\beta_{ij}\sigma(x_i-x_j).
`
The normalization scale remains the scalar
$`\lambda_i=G(1+\kappa_i)`.
:::

:::lemma_ "hilbert_correction_zero_sum" (uses := "hilbert_correction") (lean := "ComparatorAdaptiveNetworkRegret.hilbertCorrection_sum_eq_zero")
The vector correction sums to zero:
$$`
 \sum_i c_i(x)=0.
`
:::

:::proof "hilbert_correction_zero_sum"
Let $`S=\sum_i\sum_j\beta_{ij}\sigma(x_i-x_j)`.  Commute the two finite sums,
use symmetry of $`\beta`, rewrite $`x_i-x_j=-(x_j-x_i)`, and apply
`edgeUnit_neg`; this gives $`S=-S`.  Consequently $`2S=0`, and
`smul_eq_zero` with $`2\ne0` yields $`S=0`.  Pull the common scalar
$`GN` outside the sum with `Finset.smul_sum` and rewrite by $`S=0`.  This
argument uses only the additive structure and the real scalar action, not the
inner product.
:::

:::lemma_ "hilbert_correction_payment" (uses := "hilbert_disagreement_and_tv") (lean := "ComparatorAdaptiveNetworkRegret.hilbertCorrection_payment")
For every common $`u\in\mathcal H`,
$$`
 \frac1N\sum_i\langle c_i(x),x_i-u\rangle
 =G\operatorname{TV}^{\mathcal H}_\beta(x).
`
:::

:::proof "hilbert_correction_payment"
Define the ordered-pair summand
$`f_{ij}=\beta_{ij}\langle\sigma(x_i-x_j),x_i-u\rangle`.  Symmetry of
$`\beta`, oddness of $`\sigma`, `inner_neg_left`, and `inner_sub_right` give
$$`
 f_{ij}+f_{ji}
 =\beta_{ij}\langle\sigma(x_i-x_j),x_i-x_j\rangle
 =\beta_{ij}\|x_i-x_j\|.
`
Commuting the finite sums shows the transposed sum equals the original one, so
twice the sum of $`f_{ij}` is the weighted norm sum.  Expanding
`hilbertCorrection` uses `inner_smul_left` and `sum_inner`; unfolding `average`
and `weightedHilbertTV` then cancels the nonzero node count with `field_simp`.
The comparator disappears inside each paired difference, so the checked proof
does not invoke the zero-sum theorem separately.
:::

:::lemma_ "hilbert_correction_bound" (uses := "hilbert_correction,edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.norm_hilbertCorrection_le")
For $`G\ge0`, each correction obeys
$$`
 \|c_i(x)\|\le G\kappa_i.
`
:::

:::proof "hilbert_correction_bound"
Apply `norm_sum_le`, the norm-of-smul identity, nonnegativity of $`\beta`, and
$`\|\sigma(v)\|\le1`:
$$`
 \left\|GN\sum_j\beta_{ij}\sigma_{ij}\right\|
 \le GN\sum_j\beta_{ij}\|\sigma_{ij}\|
 \le GN\sum_j\beta_{ij}=G\kappa_i.
`
As in the scalar case, separate the finite-sum norm estimate from the final
unfolding of incident load.
:::

:::corollary "hilbert_feedback_unit_ball" (uses := "local_scale") (lean := "ComparatorAdaptiveNetworkRegret.norm_normalizedHilbertFeedback_le_one")
If $`G>0` and $`\|g_i\|\le G`, then
$$`
 \left\|\frac{g_i+c_i}{\lambda_i}\right\|\le1.
`
:::

:::proof "hilbert_feedback_unit_ball" (uses := "hilbert_correction_bound")
Use the norm triangle inequality and
{bpref "hilbert_correction_bound"}[] to bound the numerator by
$`G(1+\kappa_i)=\lambda_i`.  Rewrite scalar division as smultiplication by the
inverse, use `norm_smul`, and divide by $`\lambda_i>0`.
:::

:::proposition "hilbert_one_round_reduction" (lean := "ComparatorAdaptiveNetworkRegret.hilbertOneRoundNetworkToLinearReduction")
For $`G>0`, valid Hilbert subgradients, and admissible weights,
$$`
 r_t^{\mathrm{net}}(u)
 \le\frac1N\sum_i
 \langle g_{i,t}+c_{i,t},x_{i,t}-u\rangle.
`
:::

:::proof "hilbert_one_round_reduction" (uses := "hilbert_bounded_subgradients_lipschitz,hilbert_cut_domination,hilbert_correction_payment")
Repeat the scalar add-and-subtract argument, using
{bpref "hilbert_bounded_subgradients_lipschitz"}[] on cross evaluations and the
supporting-vector inequality on diagonal terms.  This yields an obstruction
$`GD_N^{\mathcal H}(x_t)`.  Bound it by
{bpref "hilbert_cut_domination"}[] and replace graph TV by
{bpref "hilbert_correction_payment"}[the correction inner product].  All
remaining normalization is finite-sum algebra.
:::

:::theorem "hilbert_black_box_transfer" (uses := "hilbert_regret_interfaces") (lean := "ComparatorAdaptiveNetworkRegret.hilbertBlackBoxNodewiseTransfer")
If node $`i` has realized inner-product regret certificate
$`\mathcal R_i:\mathcal H\to\mathbb R`, then
$$`
 R_T^{\mathrm{net}}(u)
 \le\frac1N\sum_i\mathcal R_i(\lambda_i u).
`
:::

:::proof "hilbert_black_box_transfer" (uses := "hilbert_one_round_reduction,hilbert_feedback_unit_ball")
Write $`x_i=\lambda_i^{-1}a_i` and
$`z_i=\lambda_i^{-1}(g_i+c_i)`.  Bilinearity gives the pointwise identity
$$`
 \langle g_i+c_i,x_i-u\rangle
 =\langle z_i,a_i-\lambda_i u\rangle.
`
Sum {bpref "hilbert_one_round_reduction"}[] over time, commute finite sums, and
apply node $`i`'s realized certificate at $`\lambda_i u`.
{bpref "hilbert_feedback_unit_ball"}[] verifies the base learner's feedback
domain.  This is exactly the scalar transfer proof with multiplication replaced
by the real inner product.
:::

# Supplementary proofs for radial KT

We suppress the endowment argument of $`F_t^{\mathrm{KT}}` and
$`h_t^{\mathrm{KT}}` for simplicity.

:::definition "radial_kt_trace" (uses := "edge_unit_direction,kt_potential_prediction,kt_trace_indexing") (lean := "ComparatorAdaptiveNetworkRegret.hilbertKTState, ComparatorAdaptiveNetworkRegret.radialKTPrediction, ComparatorAdaptiveNetworkRegret.radialKTAction, ComparatorAdaptiveNetworkRegret.extendFinHilbertFeedback, ComparatorAdaptiveNetworkRegret.IsRadialKTTrace")
For Hilbert feedback $`z_0,z_1,\ldots`, set
$$`
 S_t=-\sum_{k<t}z_k,
 \qquad
 a_t=h_{t+1}^{\mathrm{KT}}(\|S_t\|)\,\sigma(S_t),
`
where $`\sigma(0)=0` and $`\sigma(s)=s/\|s\|` otherwise.  Thus the
prediction magnitude is precisely scalar KT and its direction is the current
cumulative negative-feedback direction.  `extendFinHilbertFeedback` and
`IsRadialKTTrace` use the same zero-based finite-trace convention as scalar
KT.
:::

:::lemma_ "radial_kt_squared_radius_convexity" (uses := "kt_potential_prediction,kt_domains") (lean := "ComparatorAdaptiveNetworkRegret.ktPotential_sqrt_convexOn")
For $`t\ge1` and $`\eta>0`, the squared-radius potential
$$`
 \Phi_t(u)=F_t^{\mathrm{KT}}(\sqrt u)
`
is convex on $`0\le u\le t^2`.  This is the precise analytic property that
allows interpolation between opposite unit feedbacks in a Hilbert space.
:::

:::proof "radial_kt_squared_radius_convexity"
Put $`D=[0,t^2]` and $`a=(t+1)/2`.  For $`n\in\mathbb N`, define
$$`
 \begin{aligned}
 L_n(q)={}&\operatorname{logGammaSeq}_n(a+\sqrt q/2)\\
          &+\operatorname{logGammaSeq}_n(a-\sqrt q/2)\\
          &-2\operatorname{logGammaSeq}_n(a).
 \end{aligned}
`
and $`A_n(q)=F_t^{\mathrm{KT}}(0)e^{L_n(q)}`.  Expanding Mathlib's finite
Bohr--Mollerup sequence and using $`(\sqrt q)^2=q` gives the exact product-log
identity
$$`
 L_n(q)=\sum_{m=0}^{n}
   -\log\!\left(1-\frac{q}{4(a+m)^2}\right).
`

For $`d>t^2`, the local helper `logBarrier_convexOn` proves
$`q\mapsto-\log(1-q/d)` convex on $`D`: it computes first derivative
$`1/(d-q)` and second derivative $`1/(d-q)^2`, then applies
`convexOn_of_hasDerivWithinAt2_nonneg`.  Since
$`t^2<4(a+m)^2`, summing these barrier inequalities proves convexity of
$`L_n`.  Monotonicity and convexity of `Real.exp` turn the resulting log
inequality into convexity of $`e^{L_n}`; multiply by the nonnegative value
$`F_t^{\mathrm{KT}}(0)` to obtain convexity of $`A_n`.

Finally, `Real.BohrMollerup.tendsto_log_gamma` at the three positive arguments
shows $`A_n(q)\to F_t^{\mathrm{KT}}(\sqrt q)` for every $`q\in D`; positivity of
Gamma and `Real.exp_log` verify the limiting algebra.  Apply
`le_of_tendsto_of_tendsto` to the finite-$`n` convexity inequality at an
arbitrary convex combination in $`D`.  This passes convexity to the pointwise
limit without differentiating an infinite series or treating $`q=0`
separately.
:::

:::lemma_ "radial_kt_scalar_kernel" (uses := "kt_potential_prediction") (lean := "ComparatorAdaptiveNetworkRegret.kt_radial_one_step_kernel")
Let $`0\le r\le t-1`, $`0\le\rho\le1`, and $`|q|\le\rho`.  The radial KT
potential satisfies
$$`
 F_{t-1}^{\mathrm{KT}}(r)-q h_t^{\mathrm{KT}}(r)
 \ge
 F_t^{\mathrm{KT}}\!\left(
   \sqrt{r^2-2rq+\rho^2}\right).
`
This scalar three-parameter inequality is the analytic kernel of the
Hilbert-space step; $`r`, $`q`, and $`\rho` represent a state norm, a radial
projection, and a feedback norm, respectively.
:::

:::proof "radial_kt_scalar_kernel" (uses := "radial_kt_squared_radius_convexity,kt_gamma_shift_recurrences,kt_endpoint_sum_difference,kt_potential_convex")
Set
$$`
 Q=r^2-2rq+1,
 \qquad Q_\rho=r^2-2rq+\rho^2.
`
From $`|q|\le\rho\le1`, `sq_le_sq` proves $`0\le Q_\rho\le Q`; elementary
square estimates put both values in $`[0,t^2]`.  First show
$`F_t^{\mathrm{KT}}(0)\le F_t^{\mathrm{KT}}(\sqrt Q)` by applying scalar convexity of $`F_t^{\mathrm{KT}}` at
$`-\sqrt Q` and $`\sqrt Q` and using evenness.  If $`Q>0`, write
$`Q_\rho=(Q_\rho/Q)Q+(1-Q_\rho/Q)0`.  Squared-radius convexity and the minimum
inequality then give
$`F_t^{\mathrm{KT}}(\sqrt{Q_\rho})\le F_t^{\mathrm{KT}}(\sqrt Q)`; the case $`Q=0` is immediate.

Now take $`\alpha=(1-q)/2` and $`\beta=(1+q)/2`.  The projection bound gives
nonnegative weights summing to one, and
$$`
 Q=\alpha(r+1)^2+\beta(r-1)^2.
`
Apply {bpref "radial_kt_squared_radius_convexity"}[] again.  Rewrite both
square roots with `Real.sqrt_sq_eq_abs`; nonnegativity handles $`r+1`, while
evenness of the potential handles the possible sign of $`r-1`.  Finally the
half-sum and half-difference identities give
$$`
 \alpha F_t^{\mathrm{KT}}(r+1)+\beta F_t^{\mathrm{KT}}(r-1)
 =F_{t-1}^{\mathrm{KT}}(r)-q h_t^{\mathrm{KT}}(r).
`
The two radius identities are `ktPotential_eq_half_sum` and
`ktPrediction_eq_half_difference`; `ring` matches their coefficients with
$`\alpha,\beta`.
:::

:::lemma_ "radial_kt_one_step" (uses := "radial_kt_trace") (lean := "ComparatorAdaptiveNetworkRegret.radialKT_one_step")
For $`\|S\|\le t-1` and $`\|z\|\le1`, radial KT obeys
$$`
 F_{t-1}^{\mathrm{KT}}(\|S\|)
 -\langle z,h_t^{\mathrm{KT}}(\|S\|)\sigma(S)\rangle
 \ge F_t^{\mathrm{KT}}(\|S-z\|).
`
:::

:::proof "radial_kt_one_step" (uses := "radial_kt_scalar_kernel")
Set $`r=\|S\|`, $`\rho=\|z\|`, and
$`q=\langle z,\sigma(S)\rangle`.  The edge-direction identities give
$`\|\sigma(S)\|\le1`, so `abs_real_inner_le_norm` yields $`|q|\le\rho`.
At $`S\ne0`, unfolding `edgeUnit` and cancelling the nonzero norm gives
$`\|S\|q=\langle z,S\rangle`; the case $`S=0` simplifies directly.  Apply
{bpref "radial_kt_scalar_kernel"}[] and rewrite
$$`
 \|S-z\|^2=\|S\|^2-2\langle z,S\rangle+\|z\|^2
 =r^2-2rq+\rho^2.
`
The checked proof uses `norm_sub_sq_real`, `real_inner_comm`, and
`Real.sqrt_sq`; `inner_smul_right` rewrites the loss term to
$`q h_t^{\mathrm{KT}}(r)`.
:::

:::theorem "radial_kt_local_regret" (uses := "radial_kt_trace,hilbert_regret_interfaces,kt_restricted_conjugate") (lean := "ComparatorAdaptiveNetworkRegret.radialKT_telescope, ComparatorAdaptiveNetworkRegret.radialKT_local_regret")
For every unit-ball feedback trace and comparator $`v\in\mathcal H`,
$$`
 \sum_{t<T}\langle z_t,a_t-v\rangle
 \le \eta+{F_T^{\mathrm{KT}}}^*(\|v\|).
`
Consequently radial KT satisfies the realized Hilbert regret interface used by
the black-box transfer.
:::

:::proof "radial_kt_local_regret" (uses := "radial_kt_one_step,kt_restricted_fenchel_young")
Inductively prove $`S_{t+1}=S_t-z_t` and
$`\|S_t\|\le t` using `norm_sum_le` and the unit feedback assumption.  Apply
{bpref "radial_kt_one_step"}[] at each round and telescope to
$$`
 \sum_{t<T}\langle z_t,a_t\rangle
 \le \eta-F_T^{\mathrm{KT}}(\|S_T\|).
`
Also $`S_T=-\sum_{t<T}z_t`, hence
$$`
 -\sum_{t<T}\langle z_t,v\rangle
 =\langle S_T,v\rangle
 \le\|S_T\|\,\|v\|
`
by Cauchy--Schwarz.  Since $`\|S_T\|\le T`, apply
{bpref "kt_restricted_fenchel_young"}[] at the reachable scalar state
$`\|S_T\|` and comparator $`\|v\|`.  Expand `RealizedHilbertRegretBound`,
distribute `inner` over subtraction, and commute the finite sums to obtain the
displayed certificate.
:::

:::definition "wealth_radial_kt_trace" (uses := "radial_kt_trace") (lean := "ComparatorAdaptiveNetworkRegret.radialKTWealth, ComparatorAdaptiveNetworkRegret.radialKTWealthAction, ComparatorAdaptiveNetworkRegret.radialKTWealth_succ, ComparatorAdaptiveNetworkRegret.IsRadialWealthKTTrace")
Wealth-based radial KT retains scalar wealth $`W_0=\eta` and uses
$$`
 a_t=\frac{W_{t-1}}t S_{t-1},
 \qquad W_t=W_{t-1}-\langle z_t,a_t\rangle.
`
The state still satisfies $`S_t=S_{t-1}-z_t`. In Lean,
`radialKTWealthAction` uses zero-based rounds and only preceding feedback.
:::

:::lemma_ "wealth_radial_kt_potential_bound" (uses := "wealth_radial_kt_trace,radial_kt_one_step") (lean := "ComparatorAdaptiveNetworkRegret.radialKTPrediction_eq_smul, ComparatorAdaptiveNetworkRegret.radialKTWealth_potential_lower_bound, ComparatorAdaptiveNetworkRegret.radialKTWealth_telescope")
For unit-ball feedback, $`W_T\ge F_T^{\mathrm{KT}}(\|S_T\|)`.
Consequently,
$$`
 \sum_{t=1}^T\langle z_t,a_t\rangle
 \le\eta-F_T^{\mathrm{KT}}(\|S_T\|).
`
:::

:::proof "wealth_radial_kt_potential_bound"
The wealth multiplier is
$`1-\langle z_t,S_{t-1}\rangle/t\ge0`, since Cauchy--Schwarz and
$`\|S_{t-1}\|\le t-1` bound its inner product. Multiply the preceding
potential lower bound by this multiplier and apply
{bpref "radial_kt_one_step"}[the radial one-step inequality]. The identity
$`h_t^{\mathrm{KT}}(\|S\|)\sigma(S)=F_{t-1}^{\mathrm{KT}}(\|S\|)S/t` identifies the potential
update, including $`S=0`. Induction proves the lower bound; the exact wealth
recursion telescopes to the displayed sum.
:::

:::theorem "wealth_radial_kt_local_regret" (uses := "wealth_radial_kt_potential_bound,kt_restricted_conjugate") (lean := "ComparatorAdaptiveNetworkRegret.radialKT_wealth_local_regret")
Wealth-based radial KT has the same local certificate as potential-based radial KT:
$$`
 \sum_{t=1}^T\langle z_t,a_t-v\rangle
 \le\eta+{F_T^{\mathrm{KT}}}^*(\|v\|).
`
:::

:::proof "wealth_radial_kt_local_regret"
Combine {bpref "wealth_radial_kt_potential_bound"}[] with
$`\langle S_T,v\rangle\le\|S_T\|\|v\|` and
{bpref "kt_restricted_fenchel_young"}[] at $`\|S_T\|\le T`.
:::

:::definition "corrected_radial_kt_trace" (uses := "radial_kt_trace,wealth_radial_kt_trace,proportional_endowment,hilbert_regret_interfaces") (lean := "ComparatorAdaptiveNetworkRegret.IsLocallyScaledRadialKTTrace, ComparatorAdaptiveNetworkRegret.IsLocallyScaledRadialWealthKTTrace")
At node $`i`, feed radial KT the normalized augmented Hilbert feedback and use
endowment
$$`
 \eta_i=\epsilon\frac{\lambda_i}{\bar\lambda_\beta}.
`
The two trace predicates select potential-based or wealth-based radial KT.
Both fix the recursion without using the final horizon or comparator.
:::

:::corollary "locally_scaled_radial_kt_network_regret" (uses := "corrected_radial_kt_trace,network_regret") (lean := "ComparatorAdaptiveNetworkRegret.locally_scaled_radial_kt_network_regret, ComparatorAdaptiveNetworkRegret.locally_scaled_radial_wealth_kt_network_regret")
For every $`u\in\mathcal H`, either corrected radial-KT variant satisfies
$$`
 R_T^{\mathrm{net}}(u)
 \le
 \bar\lambda_\beta\|u\|
 \sqrt{T\log\!\left(
   1+\frac{24T^2\bar\lambda_\beta^2\|u\|^2}{\epsilon^2}
 \right)}
 +\epsilon\left(1-\frac1{e\sqrt{\pi T}}\right).
`
This is the scalar KT network bound with $`|u|` replaced by the Hilbert norm.
Lean states it as `play.regret u ≤ ktEnvelope T ε (correction.averageScale * ‖u‖)`.
:::

:::proof "locally_scaled_radial_kt_network_regret" (uses := "hilbert_black_box_transfer,hilbert_feedback_unit_ball,radial_kt_local_regret,wealth_radial_kt_local_regret,average_kt_conjugate_envelope,kt_scale_and_endowment_positivity")
Use {bpref "hilbert_feedback_unit_ball"}[] to verify that each corrected node
trace has unit-ball feedback. Apply the appropriate
{bpref "radial_kt_local_regret"}[potential] or
{bpref "wealth_radial_kt_local_regret"}[wealth] certificate with comparator
$`\lambda_i u`. Positivity of $`\lambda_i` gives
$`\|\lambda_i u\|=\lambda_i\|u\|`, so
{bpref "hilbert_black_box_transfer"}[] leaves the finite average
$$`
 \frac1N\sum_i\left(
   \eta_i+{F_T^{\mathrm{KT}}}^*(\lambda_i\|u\|)
 \right).
`
Apply {bpref "average_kt_conjugate_envelope"}[] with scalar comparator
$`\|u\|`; the Lean declaration used here is `average_kt_envelope`.  The
proportional-endowment ratio makes the logarithm common, and
the average endowment is $`\epsilon`; unfold `ktEnvelope` to obtain the stated
constant-$`24` formula.
:::

:::theorem "universal_half_hilbert_tv" (uses := "hilbert_disagreement_and_tv") (lean := "ComparatorAdaptiveNetworkRegret.universal_half_hilbertTV")
On every connected graph,
$$`
 D_N^{\mathcal H}(x)\le\frac12
 \operatorname{TV}_{\mathcal G}^{\mathcal H}(x).
`
:::

:::proof "universal_half_hilbert_tv" (uses := "universal_half_tv,topology_tree_componentwise_minimal")
For an arbitrary `PathSystem`, route each ordered pair $`(i,j)` along its
specified path.  The private helper
`norm_sub_le_walk_edge_sum` inducts on a `SimpleGraph.Walk` and repeatedly
applies `norm_sub_le_norm_sub_add_norm_sub`, giving
$$`
 \|x_i-x_j\|\le\sum_{e\in P_{ij}}\|\Delta_e x\|.
`
The route is a path, so its edge list is duplicate-free and has no diagonal
edge.  `half_ordered_edge_sum_eq_list_sum` therefore rewrites the undirected
path sum as half of the corresponding ordered-pair sum.  Summing over all
endpoint pairs, scaling by $`N^{-2}`, and commuting the four finite sums proves
the reusable bound
`hilbertDisagreement_le_pathWeights routes prediction`.

Connectedness supplies $`N\ge1`, including the singleton case.
`Connected.exists_isTree_le` supplies $`T\le\mathcal G`.  The weights
`halfGraphWeights T` are supported on $`T` and are feasible by
`halfGraphWeights_admissible`.  Apply
`tree_pathWeights_componentwise_minimal` to obtain, coordinatewise,
$$`
 \beta^{\mathrm{path}}_{ij}\le
 (\mathrm{halfGraphWeights}\ T)_{ij}\le
 (\mathrm{halfGraphWeights}\ \mathcal G)_{ij}.
`
The second inequality uses $`T\le\mathcal G`; multiplying by nonnegative
edge norms and summing makes weighted Hilbert TV monotone.  The helper
`weightedHilbertTV_halfGraphWeights` unfolds both edge systems, splits on
adjacency, and pulls $`1/2` through both finite sums to identify this last TV
with one half of the unit graph TV. This argument also covers the singleton
graph, whose tree has no edges. No inner product is used in this proof.
:::
