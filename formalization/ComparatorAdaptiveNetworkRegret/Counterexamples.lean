import ComparatorAdaptiveNetworkRegret.KT
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Matrix.Stochastic

open scoped BigOperators Matrix
open Filter Topology Asymptotics

namespace ComparatorAdaptiveNetworkRegret

noncomputable section

/-!
# Counterexamples for uncorrected and state-averaged KT

This module proves the negative results in paper Section `sec:counterexamples`
and Appendices `app:counterexamples` and `app:kt-asymptotics`.  The loss streams below are functions of closed-form states,
not of recursively generated predictions.  Separate trajectory lemmas say
that the independent and mixed recursions reproduce those closed forms.  This
makes precise the manuscript's claim that every kink can be fixed in advance.
-/

/-! ## Shared two-node and loss notation -/

/-- The two nodes used in both counterexamples.  Index `0` is the high-state
node and index `1` is the low-state node.

Paper: `prop:independent-failure`.
-/
abbrev CounterexampleNode := Fin 2

/-- The high-state node `H`.
-/
def highNode : CounterexampleNode := 0

/-- The low-state node `L`.
-/
def lowNode : CounterexampleNode := 1

/-- A two-node profile specified by its high and low coordinates.
-/
def twoNodeProfile (high low : ℝ) : CounterexampleNode → ℝ :=
  fun i => if i = highNode then high else low

@[simp] lemma twoNodeProfile_high (high low : ℝ) :
    twoNodeProfile high low highNode = high := by
  simp [twoNodeProfile, highNode]

@[simp] lemma twoNodeProfile_low (high low : ℝ) :
    twoNodeProfile high low lowNode = low := by
  simp [twoNodeProfile, highNode, lowNode]

/-- The arithmetic mean of a two-node profile.

Paper: `eq:mean-disagreement-recursion`.
-/
def twoNodeMean (state : CounterexampleNode → ℝ) : ℝ :=
  (state highNode + state lowNode) / 2

/-- Half the high-minus-low gap of a two-node profile.

Paper: `eq:mean-disagreement-recursion`.
-/
def twoNodeDisagreement (state : CounterexampleNode → ℝ) : ℝ :=
  (state highNode - state lowNode) / 2

/-- An affine scalar loss with the prescribed slope. -/
def affineLoss (slope : ℝ) : ℝ → ℝ :=
  fun x => slope * x

/-- The continuous convex kink with left slope `leftSlope`, right slope
`rightSlope`, and kink location `kink`.

Paper: `eq:kink-loss`.
-/
def kinkLoss (leftSlope rightSlope kink : ℝ) : ℝ → ℝ :=
  fun x => if x ≤ kink then leftSlope * x
    else leftSlope * kink + rightSlope * (x - kink)

/-- An affine loss has globally bounded subgradients when its slope does.

Proof: unfold `affineLoss` and `IsSubgradientAt`.  The supporting-line
inequality forces every subgradient to equal `slope`; convexity is the affine
case of `ConvexOn`.
-/
theorem affineLoss_uniformlyBoundedSubgradients
    {slope G : ℝ} (hslope : |slope| ≤ G) :
    UniformlyBoundedSubgradients G (affineLoss slope) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [affineLoss, smul_eq_mul]
    ring_nf
    linarith
  · intro x
    refine ⟨slope, ?_⟩
    intro y
    simp only [affineLoss]
    ring_nf
    exact le_rfl
  · intro x g hg
    have h₁ := hg (x + 1)
    have h₂ := hg (x - 1)
    simp only [affineLoss] at h₁ h₂
    have : g = slope := by linarith
    simpa [this] using hslope

/-- A continuous kink is convex when its slope increases, and all its
subgradients lie between the two one-sided slopes.

Proof: rewrite the loss as
`leftSlope * x + (rightSlope - leftSlope) * max (x - kink) 0`.
Convexity follows from convexity of `max` and the nonnegative coefficient.
For the uniform bound, split into `x < kink`, `x = kink`, and `kink < x`;
the supporting-line predicate gives respectively the left slope, the interval
between slopes, and the right slope.
-/
theorem kinkLoss_uniformlyBoundedSubgradients
    {leftSlope rightSlope kink G : ℝ}
    (hslopes : leftSlope ≤ rightSlope)
    (hleft : |leftSlope| ≤ G) (hright : |rightSlope| ≤ G) :
    UniformlyBoundedSubgradients G
      (kinkLoss leftSlope rightSlope kink) := by
  refine ⟨?_, ?_, ?_⟩
  · have affine_convex (m c : ℝ) :
        ConvexOn ℝ Set.univ (fun x : ℝ => m * x + c) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b _ _ hab
      simp only [smul_eq_mul]
      have hc : a * c + b * c = c := by
        rw [← add_mul, hab, one_mul]
      nlinarith
    have hmax := (affine_convex leftSlope 0).sup
      (affine_convex rightSlope ((leftSlope - rightSlope) * kink))
    apply hmax.congr
    intro x _
    simp only [Pi.sup_apply]
    unfold kinkLoss
    split_ifs with hx
    · rw [max_eq_left]
      · ring
      · have hdiff : 0 ≤ (rightSlope - leftSlope) * (kink - x) :=
          mul_nonneg (sub_nonneg.mpr hslopes) (sub_nonneg.mpr hx)
        nlinarith
    · rw [max_eq_right]
      · ring
      · have hx' : kink < x := lt_of_not_ge hx
        have hdiff : 0 ≤ (rightSlope - leftSlope) * (x - kink) :=
          mul_nonneg (sub_nonneg.mpr hslopes) (sub_nonneg.mpr hx'.le)
        nlinarith
  · intro x
    by_cases hx : x ≤ kink
    · exact ⟨leftSlope, by
        intro y
        unfold kinkLoss
        rw [ite_eq_left hx]
        split_ifs with hy
        · ring_nf
          exact le_rfl
        · have hy' : kink < y := lt_of_not_ge hy
          nlinarith⟩
    · exact ⟨rightSlope, by
        intro y
        unfold kinkLoss
        rw [ite_eq_right hx]
        split_ifs with hy
        · have hx' : kink < x := lt_of_not_ge hx
          nlinarith
        · ring_nf
          exact le_rfl⟩
  · intro x g hg
    have hleftbound : leftSlope ≤ g := by
      have h := hg (x - 1)
      unfold kinkLoss at h
      split_ifs at h <;> nlinarith
    have hrightbound : g ≤ rightSlope := by
      have h := hg (x + 1)
      unfold kinkLoss at h
      split_ifs at h <;> nlinarith
    rw [abs_le]
    constructor
    · have := (abs_le.mp hleft).1
      linarith
    · have := (abs_le.mp hright).2
      linarith

/-- The left slope is a valid subgradient at the kink.

Proof: for `y ≤ kink` the supporting inequality is equality; for
`kink < y`, it reduces to
`leftSlope * (y - kink) ≤ rightSlope * (y - kink)`.
-/
theorem kinkLoss_leftSlope_subgradient
    {leftSlope rightSlope kink : ℝ}
    (hslopes : leftSlope ≤ rightSlope) :
    IsSubgradientAt (kinkLoss leftSlope rightSlope kink)
      leftSlope kink := by
  intro y
  rw [show kinkLoss leftSlope rightSlope kink kink = leftSlope * kink by
    simp [kinkLoss]]
  unfold kinkLoss
  split_ifs with hy
  · ring_nf
    exact le_rfl
  · have hy' : kink < y := lt_of_not_ge hy
    nlinarith

private lemma ktPotential_pos_of_mem {t : ℕ} {ε s : ℝ} (hε : 0 < ε)
    (hs : s ∈ ktPotentialDomain t) : 0 < ktPotential t ε s := by
  have habs : |s| < (t : ℝ) + 1 := hs
  have hleft := (abs_lt.mp habs).1
  have hright := (abs_lt.mp habs).2
  have harg₁ : 0 < ((t : ℝ) + 1 + s) / 2 := by linarith
  have harg₂ : 0 < ((t : ℝ) + 1 - s) / 2 := by linarith
  unfold ktPotential
  have hΓ₁ := Real.Gamma_pos_of_pos harg₁
  have hΓ₂ := Real.Gamma_pos_of_pos harg₂
  have hΓt := Real.Gamma_pos_of_pos
    (show 0 < (t : ℝ) + 1 by positivity)
  positivity

private lemma ktPotential_even (t : ℕ) (ε s : ℝ) :
    ktPotential t ε (-s) = ktPotential t ε s := by
  unfold ktPotential
  rw [show ((t : ℝ) + 1 + -s) / 2 = ((t : ℝ) + 1 - s) / 2 by ring,
    show ((t : ℝ) + 1 - -s) / 2 = ((t : ℝ) + 1 + s) / 2 by ring,
    mul_comm]
  ring

private lemma ktPotential_mono_nonnegative {t : ℕ} {ε x y : ℝ}
    (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ∈ ktPotentialDomain t) :
    ktPotential t ε x ≤ ktPotential t ε y := by
  by_cases hx0 : x = 0
  · subst x
    have hny : -y ∈ ktPotentialDomain t := by
      simpa [ktPotentialDomain, abs_neg] using hy
    have hconv := ktPotential_convexOn t hε
    have hconvineq : ∀ ⦃u⦄, u ∈ ktPotentialDomain t →
        ∀ ⦃v⦄, v ∈ ktPotentialDomain t →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          ktPotential t ε (a • u + b • v) ≤
            a • ktPotential t ε u + b • ktPotential t ε v := hconv.2
    have hmid := hconvineq hny hy
      (a := (1 / 2 : ℝ)) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * -y + 1 / 2 * y = 0 by ring,
      ktPotential_even t ε y] at hmid
    nlinarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hnx : -x ∈ ktPotentialDomain t := by
      have habsy : |y| < (t : ℝ) + 1 := hy
      have habsx : |x| ≤ |y| := by
        rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
        exact hxy
      simpa [ktPotentialDomain, abs_neg] using lt_of_le_of_lt habsx habsy
    have hxin : x ∈ ktPotentialDomain t := by
      have habsy : |y| < (t : ℝ) + 1 := hy
      have habsx : |x| ≤ |y| := by
        rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
        exact hxy
      exact lt_of_le_of_lt habsx habsy
    rcases eq_or_lt_of_le hxy with rfl | hxylt
    · exact le_rfl
    · have hslope := (ktPotential_convexOn t hε).slope_mono_adjacent
        hnx hy (by linarith) hxylt
      rw [ktPotential_even t ε x] at hslope
      have hden : 0 < y - x := sub_pos.mpr hxylt
      have hquot : 0 ≤
          (ktPotential t ε y - ktPotential t ε x) / (y - x) := by
        simpa using hslope
      have hnum : 0 ≤ ktPotential t ε y - ktPotential t ε x := by
        have hmul := mul_nonneg hquot hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at hmul
      exact sub_nonneg.mp hnum

/-- Positive-endowment KT predictions are strictly increasing on the
nonnegative reachable prediction interval. -/
theorem ktPrediction_strictMonoOn_nonnegative
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (ktPrediction t ε)
      (Set.Icc 0 ((t : ℝ) - 1)) := by
  intro x hx y hy hxy
  have htpos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hdomy : y ∈ ktPredictionDomain t := by
    rw [ktPredictionDomain]
    simpa [abs_of_nonneg hy.1] using hy.2
  have hprevy := ktPredictionDomain_subset_previous_potentialDomain ht hdomy
  have hpotpos := ktPotential_pos_of_mem hε hprevy
  have hpotmono := ktPotential_mono_nonnegative hε hx.1 hxy.le hprevy
  unfold ktPrediction
  have hxdiv : x / (t : ℝ) < y / (t : ℝ) := by
    exact (div_lt_div_iff_of_pos_right htpos).mpr hxy
  have hxdivnonneg : 0 ≤ x / (t : ℝ) := div_nonneg hx.1 htpos.le
  calc
    x / (t : ℝ) * ktPotential (t - 1) ε x ≤
        x / (t : ℝ) * ktPotential (t - 1) ε y :=
      mul_le_mul_of_nonneg_left hpotmono hxdivnonneg
    _ < y / (t : ℝ) * ktPotential (t - 1) ε y :=
      mul_lt_mul_of_pos_right hxdiv hpotpos

/-- Average own-node loss difference, as opposed to cross-evaluated network
regret.
-/
def localRoundRegret
    (loss : CounterexampleNode → ℝ → ℝ)
    (prediction : CounterexampleNode → ℝ) (comparator : ℝ) : ℝ :=
  average (fun i => loss i (prediction i) - loss i comparator)

/-! ## Independent local KT -/

/-- The constant subgradients shared by both counterexamples.

Paper: `eq:counterexample-gradients`.
-/
def independentGradient : CounterexampleNode → ℝ :=
  twoNodeProfile (-(17 / 18 : ℝ)) (-(1 / 18 : ℝ))

/-- Closed-form high-node state immediately before one-based round `t`.
-/
def independentHighState (t : ℕ) : ℝ :=
  (17 / 18 : ℝ) * ((t - 1 : ℕ) : ℝ)

/-- Closed-form low-node state immediately before one-based round `t`.
-/
def independentLowState (t : ℕ) : ℝ :=
  (1 / 18 : ℝ) * ((t - 1 : ℕ) : ℝ)

/-- The complete closed-form independent state before round `t`.
-/
def independentState (t : ℕ) : CounterexampleNode → ℝ :=
  twoNodeProfile (independentHighState t) (independentLowState t)

/-- The high-node KT prediction from its explicit independent state.

The positive endowment is an explicit argument; later results assume
`0 < ε`.
-/
noncomputable def independentHighPrediction (ε : ℝ) (t : ℕ) : ℝ :=
  ktPrediction t ε (independentHighState t)

/-- The low-node KT prediction from its explicit independent state.
-/
noncomputable def independentLowPrediction (ε : ℝ) (t : ℕ) : ℝ :=
  ktPrediction t ε (independentLowState t)

/-- The complete independent prediction profile at one-based round `t`.
-/
noncomputable def independentPrediction
    (ε : ℝ) (t : ℕ) : CounterexampleNode → ℝ :=
  twoNodeProfile (independentHighPrediction ε t)
    (independentLowPrediction ε t)

/-- The affine high-node loss shared by both counterexamples.

Paper: `eq:counterexample-high-loss`.
-/
def independentHighLoss : ℝ → ℝ :=
  affineLoss (-(17 / 18 : ℝ))

/-- The low-node loss shared by both counterexamples, parameterized by the
low prediction. Round one is affine.

Paper: `cex:two-node-kink`, `eq:kink-loss`.
-/
noncomputable def twoNodeKinkLowLoss (t : ℕ) (kink : ℝ) : ℝ → ℝ :=
  if t = 1 then affineLoss (-(1 / 18 : ℝ))
  else kinkLoss (-(1 / 18 : ℝ)) 1 kink

private theorem twoNodeKinkLowLoss_uniformlyBounded (t : ℕ) (kink : ℝ) :
    UniformlyBoundedSubgradients 1 (twoNodeKinkLowLoss t kink) := by
  unfold twoNodeKinkLowLoss
  split_ifs
  · exact affineLoss_uniformlyBoundedSubgradients
      (slope := -(1 / 18 : ℝ)) (G := 1) (by norm_num)
  · exact kinkLoss_uniformlyBoundedSubgradients
      (leftSlope := -(1 / 18 : ℝ)) (rightSlope := 1) (kink := kink)
      (G := 1) (by norm_num) (by norm_num) (by norm_num)

private theorem twoNodeKinkLowLoss_subgradient (t : ℕ) (kink : ℝ) :
    IsSubgradientAt (twoNodeKinkLowLoss t kink) (-(1 / 18 : ℝ)) kink := by
  unfold twoNodeKinkLowLoss
  split_ifs
  · intro y
    unfold affineLoss
    ring_nf
    exact le_rfl
  · exact kinkLoss_leftSlope_subgradient
      (leftSlope := -(1 / 18 : ℝ)) (rightSlope := 1) (kink := kink) (by norm_num)

/-- The low-node loss for the precomputed independent predictions. -/
noncomputable def independentLowLoss (ε : ℝ) (t : ℕ) : ℝ → ℝ :=
  twoNodeKinkLowLoss t (independentLowPrediction ε t)

/-- The fully precomputed independent loss sequence.
-/
noncomputable def independentLoss
    (ε : ℝ) (t : ℕ) : CounterexampleNode → ℝ → ℝ :=
  fun i => if i = highNode then independentHighLoss
    else independentLowLoss ε t

/-- The explicit independent states are exactly the KT accumulated-gradient
states generated by the two prescribed constant feedback streams.

Proof: unfold `ktState`, evaluate the constant `Finset.range` sums,
and use `Nat.cast_sub` under `1 ≤ t`.
-/
theorem independent_states_follow_updates
    {t : ℕ} (ht : 1 ≤ t) :
    independentHighState t =
        ktState (fun _ => -(17 / 18 : ℝ)) (t - 1) ∧
      independentLowState t =
        ktState (fun _ => -(1 / 18 : ℝ)) (t - 1) := by
  constructor <;>
    simp [independentHighState, independentLowState, ktState,
      Finset.sum_const, Nat.cast_sub ht] <;> ring

/-- The closed-form independent prediction is the action produced by the
actual zero-based KT recursion driven by that node's constant feedback.

The index shift is explicit: one-based paper round `t` is zero-based Lean
round `t - 1`.

Proof: unfold `independentPrediction`, `independentGradient`, and
`ktAction`, split `i : Fin 2`, and rewrite the corresponding state with
`independent_states_follow_updates`.  The assumption `1 ≤ t` turns
`(t - 1) + 1` back into `t`.
-/
theorem independentPrediction_eq_ktAction
    (ε : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : CounterexampleNode) :
    independentPrediction ε t i =
      ktAction ε (fun _ => independentGradient i) (t - 1) := by
  rcases independent_states_follow_updates ht with ⟨hH, hL⟩
  unfold independentPrediction independentGradient independentHighPrediction
    independentLowPrediction ktAction
  rw [Nat.sub_add_cancel ht]
  fin_cases i <;> simp [twoNodeProfile, highNode, hH, hL]

/-- On every finite horizon, each node's closed-form predictions and
prescribed feedbacks form an `IsKTTrace` with endowment `ε`.

Proof: introduce the node and finite round, unfold `IsKTTrace`, and
apply `independentPrediction_eq_ktAction` at one-based round `t.val + 1`.
Show that `extendFinFeedback` agrees with the constant feedback at every
index read by `ktState`; all such indices are strictly below `t.val`, hence
also below `T`.
-/
theorem independent_predictions_form_KTTraces
    (ε : ℝ) (T : ℕ) (i : CounterexampleNode) :
    IsKTTrace ε
      (fun t : Fin T => independentPrediction ε (t.val + 1) i)
      (fun _ : Fin T => independentGradient i) := by
  intro t
  dsimp
  rw [independentPrediction_eq_ktAction ε (Nat.le_add_left 1 t.val) i]
  unfold ktAction ktState
  congr 2
  exact Finset.sum_congr rfl fun k hk => by
    simp [extendFinFeedback, lt_trans (Finset.mem_range.mp hk) t.isLt]

/-- Both explicit independent states are legal round-`t` KT states.

Proof: unfold the two states and `ktPredictionDomain`; each absolute
value is a nonnegative constant at most one times `t - 1`.
-/
theorem independent_states_mem_predictionDomain
    {t : ℕ} (ht : 1 ≤ t) :
    independentHighState t ∈ ktPredictionDomain t ∧
      independentLowState t ∈ ktPredictionDomain t := by
  simp only [ktPredictionDomain, Set.mem_ofPred_eq]
  rw [show (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub ht, Nat.cast_one]]
  unfold independentHighState independentLowState
  constructor <;> rw [abs_of_nonneg (by positivity)] <;>
    nlinarith [show 0 ≤ ((t - 1 : ℕ) : ℝ) by positivity]

private lemma nonnegative_mem_Icc_of_mem_ktPredictionDomain
    {t : ℕ} {x : ℝ} (hx : 0 ≤ x) (hmem : x ∈ ktPredictionDomain t) :
    x ∈ Set.Icc 0 ((t : ℝ) - 1) := by
  refine ⟨hx, ?_⟩
  change |x| ≤ (t : ℝ) - 1 at hmem
  simpa [abs_of_nonneg hx] using hmem

/-- The independent low prediction is positive and strictly smaller than the
high prediction from round two onward.

Proof: use positivity of the KT Gamma factors on the legal domain and
strict monotonicity in the positive state coordinate.
-/
theorem independent_prediction_order
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    0 < independentLowPrediction ε t ∧
      independentLowPrediction ε t < independentHighPrediction ε t := by
  have ht1 : 1 ≤ t := by omega
  have hn : 0 < ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < t - 1 by omega)
  have hlow : 0 < independentLowState t := by
    unfold independentLowState
    positivity
  have hhigh : 0 < independentHighState t := by
    unfold independentHighState
    positivity
  have hlt : independentLowState t < independentHighState t := by
    unfold independentLowState independentHighState
    nlinarith
  rcases independent_states_mem_predictionDomain ht1 with ⟨hH, hL⟩
  have hlow_mem := nonnegative_mem_Icc_of_mem_ktPredictionDomain hlow.le hL
  have hhigh_mem := nonnegative_mem_Icc_of_mem_ktPredictionDomain hhigh.le hH
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 ((t : ℝ) - 1) :=
    ⟨le_rfl, sub_nonneg.mpr (by exact_mod_cast ht1)⟩
  have hmono := ktPrediction_strictMonoOn_nonnegative ht1 hε
  exact ⟨by
    simpa [independentLowPrediction, ktPrediction] using
      hmono hzero_mem hlow_mem hlow,
    hmono hlow_mem hhigh_mem hlt⟩

/-- Every precomputed independent loss is convex with globally unit-bounded
subgradients.

Proof: split on the node and apply
`affineLoss_uniformlyBoundedSubgradients` or
`kinkLoss_uniformlyBoundedSubgradients`.
-/
theorem independent_losses_uniformlyBounded
    (ε : ℝ) (t : ℕ) (i : CounterexampleNode) :
    UniformlyBoundedSubgradients 1 (independentLoss ε t i) := by
  fin_cases i
  · simpa [independentLoss, highNode, independentHighLoss] using
      affineLoss_uniformlyBoundedSubgradients
        (slope := -(17 / 18 : ℝ)) (G := 1) (by norm_num)
  · simpa [independentLoss, highNode, independentLowLoss] using
      twoNodeKinkLowLoss_uniformlyBounded t (independentLowPrediction ε t)

/-- The prescribed independent feedback is a valid local oracle response at
the corresponding precomputed prediction.
-/
theorem independent_gradient_isSubgradient
    (ε : ℝ) (t : ℕ) (i : CounterexampleNode) :
    IsSubgradientAt (independentLoss ε t i) (independentGradient i)
      (independentPrediction ε t i) := by
  fin_cases i
  · intro y
    simp [independentLoss, independentGradient, independentPrediction,
      independentHighLoss, affineLoss, twoNodeProfile, highNode]
    ring_nf
    exact le_rfl
  · simpa [independentLoss, independentGradient, independentPrediction,
      independentLowLoss, twoNodeProfile, highNode] using
      twoNodeKinkLowLoss_subgradient t (independentLowPrediction ε t)

/-- Both independent losses vanish at comparator zero.
-/
theorem independent_loss_zero
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    (i : CounterexampleNode) :
    independentLoss ε t i 0 = 0 := by
  by_cases hi : i = highNode
  · simp [independentLoss, hi, independentHighLoss, affineLoss]
  · simp only [independentLoss, ite_eq_right hi, independentLowLoss,
      twoNodeKinkLowLoss]
    by_cases ht1 : t = 1
    · simp [ht1, affineLoss]
    · have hp := (independent_prediction_order (t := t) hε (by omega)).1.le
      simp [ht1, kinkLoss, hp]

/-- Exact one-round cross-evaluated regret of the independent construction.

Proof: enumerate the two nodes, use prediction ordering to choose the
two kink branches, expand `networkRoundRegret`, and normalize the four terms.

Paper: `eq:kink-one-round-regret`.
-/
theorem independent_networkRoundRegret_eq
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    networkRoundRegret (independentLoss ε t)
        (independentPrediction ε t) 0 =
      (independentHighPrediction ε t -
        37 * independentLowPrediction ε t) / 72 := by
  have hord := independent_prediction_order hε ht
  have hzero := hord.1.le
  have hnot : ¬ independentHighPrediction ε t ≤
      independentLowPrediction ε t := not_le.mpr hord.2
  have ht1 : t ≠ 1 := by omega
  simp [networkRoundRegret, nodeCount, Fin.sum_univ_two,
    independentLoss, independentPrediction, independentHighLoss,
    independentLowLoss, affineLoss, kinkLoss, twoNodeProfile, highNode,
    twoNodeKinkLowLoss, hzero, hnot, ht1]
  ring

/-- The first independent round has zero network regret because both learners
predict zero from their initial state.
-/
theorem independent_networkRoundRegret_one
    {ε : ℝ} (_hε : 0 < ε) :
    networkRoundRegret (independentLoss ε 1)
      (independentPrediction ε 1) 0 = 0 := by
  norm_num [networkRoundRegret, nodeCount, Fin.sum_univ_two,
    independentLoss, independentPrediction, independentHighLoss,
    independentLowLoss, independentHighPrediction, independentLowPrediction,
    independentHighState, independentLowState, ktPrediction, affineLoss,
    twoNodeKinkLowLoss, twoNodeProfile, highNode]

/-- Cumulative independent network regret over the one-based rounds
`1, ..., T`.

Paper: `prop:independent-failure`.
-/
noncomputable def independentNetworkRegret (ε : ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T,
    networkRoundRegret (independentLoss ε (k + 1))
      (independentPrediction ε (k + 1)) 0

/-- The range-indexed cumulative quantity is exactly `Core.networkRegret`
on the finite round type `Fin T`.

Proof: unfold `independentNetworkRegret` and `networkRegret`, then use
`Fin.sum_univ_eq_sum_range`; the two summands are definitionally equal after
reducing the value of the `Fin T` index.

Paper: `prop:independent-failure`.
-/
theorem independentNetworkRegret_eq_networkRegret
    (ε : ℝ) (T : ℕ) :
    independentNetworkRegret ε T =
      networkRegret
        (fun t : Fin T => independentLoss ε (t.val + 1))
        (fun t : Fin T => independentPrediction ε (t.val + 1)) 0 := by
  unfold independentNetworkRegret networkRegret
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun k => networkRoundRegret (independentLoss ε (k + 1))
      (independentPrediction ε (k + 1)) 0) T

/-! ## KT asymptotic interface -/

private noncomputable def gammaStirlingRemainder (x : ℝ) : ℝ :=
  Real.log (Real.Gamma x) -
    ((x - 1 / 2) * Real.log x - x +
      (1 / 2) * Real.log (2 * Real.pi))

private lemma gammaStirlingRemainder_nat (n : ℕ) (hn : n ≠ 0) :
    gammaStirlingRemainder (n : ℝ) =
      Real.log (Stirling.stirlingSeq n) - (1 / 2) * Real.log Real.pi := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hgamma : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (n - 1)
    have hnEq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)).symm
    rw [hnEq]
    exact h
  have hfac : (n.factorial : ℝ) =
      (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn).symm
  have hlogfac : Real.log (((n - 1).factorial : ℕ) : ℝ) =
      Real.log (n.factorial : ℝ) - Real.log (n : ℝ) := by
    rw [hfac, Real.log_mul hnR
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))]
    ring
  rw [gammaStirlingRemainder, hgamma, Stirling.log_stirlingSeq_formula]
  rw [hlogfac]
  rw [show ((n : ℝ) / Real.exp 1) = (n : ℝ) / Real.exp 1 by rfl,
    Real.log_div hnR (Real.exp_ne_zero 1), Real.log_exp]
  rw [show (2 * (n : ℝ)) = (2 : ℝ) * n by ring,
    Real.log_mul (by norm_num) hnR]
  rw [show Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero]]
  ring

private lemma gammaStirlingRemainder_nat_tendsto :
    Tendsto (fun n : ℕ => gammaStirlingRemainder (n : ℝ)) atTop (nhds 0) := by
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hlog : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n))
      atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
    exact (Real.continuousAt_log (ne_of_gt hsqrt)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have hconst := hlog.sub_const ((1 / 2) * Real.log Real.pi)
  have hlimit : Real.log (Real.sqrt Real.pi) -
      (1 / 2) * Real.log Real.pi = 0 := by
    rw [Real.log_sqrt (le_of_lt Real.pi_pos)]
    ring
  rw [hlimit] at hconst
  apply hconst.congr'
  filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
  exact (gammaStirlingRemainder_nat n (Nat.ne_of_gt hn)).symm

private lemma gammaStirlingRemainder_floor_bounds (x : ℝ) (hx : 3 ≤ x) :
    gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) -
        (1 / ((⌊x⌋₊ : ℕ) : ℝ) + 1 / (((⌊x⌋₊ : ℕ) : ℝ) - 1)) ≤
      gammaStirlingRemainder x ∧
    gammaStirlingRemainder x ≤
      gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) +
        1 / ((⌊x⌋₊ : ℕ) : ℝ) := by
  let n : ℕ := ⌊x⌋₊
  let d : ℝ := x - n
  let f : ℝ → ℝ := fun y => Real.log (Real.Gamma y)
  let E : ℝ := (x - 1 / 2) * (Real.log x - Real.log n) - d
  have hx0 : 0 ≤ x := by linarith
  have hn : 3 ≤ n := by
    exact (Nat.le_floor_iff hx0).2 hx
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1pos : 0 < (n : ℝ) - 1 := by linarith
  have hd0 : 0 ≤ d := by
    exact Nat.zero_le_self_sub_floor hx0
  have hd1 : d < 1 := Nat.self_sub_floor_lt_one x
  have hxd : x = (n : ℝ) + d := by simp [d]
  have hxpos : 0 < x := by linarith
  have hcoef : 0 ≤ x - 1 / 2 := by linarith
  have hLupper : Real.log x - Real.log (n : ℝ) ≤ d / n := by
    rw [← Real.log_div hxpos.ne' hnpos.ne']
    calc
      Real.log (x / (n : ℝ)) ≤ x / n - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hxpos hnpos)
      _ = d / n := by rw [hxd]; field_simp; ring
  have hLlower : d / x ≤ Real.log x - Real.log (n : ℝ) := by
    rw [← Real.log_div hxpos.ne' hnpos.ne']
    calc
      d / x = 1 - (x / (n : ℝ))⁻¹ := by
        rw [hxd]
        field_simp
        ring
      _ ≤ Real.log (x / (n : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (div_pos hxpos hnpos)
  have hEupper : E ≤ 1 / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hLupper hcoef
    dsimp [E]
    calc
      (x - 1 / 2) * (Real.log x - Real.log (n : ℝ)) - d ≤
          (x - 1 / 2) * (d / n) - d := sub_le_sub_right hmul d
      _ ≤ 1 / (n : ℝ) := by
        apply (le_div_iff₀ hnpos).2
        field_simp [hnpos.ne']
        rw [hxd]
        nlinarith [sq_nonneg (d - 1 / 4)]
  have hElower : -(1 / (n : ℝ)) ≤ E := by
    have hmul := mul_le_mul_of_nonneg_left hLlower hcoef
    dsimp [E]
    calc
      -(1 / (n : ℝ)) ≤ (x - 1 / 2) * (d / x) - d := by
        rw [show (x - 1 / 2) * (d / x) - d = -(d / (2 * x)) by
          field_simp
          ring]
        rw [neg_le_neg_iff]
        apply (div_le_div_iff₀ (by positivity : 0 < 2 * x) hnpos).2
        have hdn : d * (n : ℝ) ≤ n := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hd1.le) hnpos.le]
        rw [hxd]
        nlinarith
      _ ≤ (x - 1 / 2) * (Real.log x - Real.log (n : ℝ)) - d :=
        sub_le_sub_right hmul d
  have hlogstep : Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) ≤
      1 / ((n : ℝ) - 1) := by
    rw [← Real.log_div hnpos.ne' hn1pos.ne']
    calc
      Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤
          (n : ℝ) / ((n : ℝ) - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hnpos hn1pos)
      _ = 1 / ((n : ℝ) - 1) := by field_simp; ring
  have hlogstep0 : 0 ≤ Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) := by
    exact sub_nonneg.mpr ((Real.strictMonoOn_log.le_iff_le hn1pos hnpos).2 (by linarith))
  have hcorrection : -1 / ((n : ℝ) - 1) ≤
      d * (Real.log ((n : ℝ) - 1) - Real.log (n : ℝ)) := by
    have hmul : d * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) ≤
        1 * (1 / ((n : ℝ) - 1)) :=
      mul_le_mul hd1.le hlogstep hlogstep0 zero_le_one
    rw [show d * (Real.log ((n : ℝ) - 1) - Real.log (n : ℝ)) =
      -(d * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1))) by ring]
    rw [show -1 / ((n : ℝ) - 1) = -(1 / ((n : ℝ) - 1)) by ring]
    rw [neg_le_neg_iff]
    simpa using hmul
  have hfrec : ∀ {y : ℝ}, 0 < y → f (y + 1) = f y + Real.log y := by
    intro y hy
    dsimp [f]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne'
      (Real.Gamma_pos_of_pos hy).ne']
    ring
  by_cases hd : d = 0
  · have hxn : x = (n : ℝ) := by linarith
    have hleft : gammaStirlingRemainder (n : ℝ) -
          (1 / (n : ℝ) + 1 / ((n : ℝ) - 1)) ≤
        gammaStirlingRemainder x := by
      rw [hxn]
      linarith [one_div_pos.mpr hnpos, one_div_pos.mpr hn1pos]
    have hright : gammaStirlingRemainder x ≤
        gammaStirlingRemainder (n : ℝ) + 1 / (n : ℝ) := by
      rw [hxn]
      linarith [one_div_pos.mpr hnpos]
    simpa only [n] using And.intro hleft hright
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hupperF : f x ≤ f n + d * Real.log n := by
      rw [hxd]
      exact Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma hfrec
        (by omega) hdpos hd1.le
    have hlowerF : f n + d * Real.log (n - 1) ≤ f x := by
      rw [hxd]
      exact Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfrec
        (by omega) hdpos
    have hcastpred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hrUpper : gammaStirlingRemainder x ≤
        gammaStirlingRemainder (n : ℝ) - E := by
      calc
        gammaStirlingRemainder x ≤
            f n + d * Real.log n -
              ((x - 1 / 2) * Real.log x - x +
                (1 / 2) * Real.log (2 * Real.pi)) := by
          exact sub_le_sub_right hupperF _
        _ = gammaStirlingRemainder (n : ℝ) - E := by
          dsimp [gammaStirlingRemainder, f, E]
          rw [hxd]
          ring
    have hrLower : gammaStirlingRemainder (n : ℝ) - E +
          d * (Real.log ((n : ℝ) - 1) - Real.log n) ≤
        gammaStirlingRemainder x := by
      calc
        gammaStirlingRemainder (n : ℝ) - E +
            d * (Real.log ((n : ℝ) - 1) - Real.log n) =
            f n + d * Real.log ((n : ℝ) - 1) -
              ((x - 1 / 2) * Real.log x - x +
                (1 / 2) * Real.log (2 * Real.pi)) := by
          dsimp [gammaStirlingRemainder, f, E]
          rw [hxd]
          ring
        _ ≤ gammaStirlingRemainder x := by
          exact sub_le_sub_right hlowerF _
    dsimp [n] at *
    have hnegE : -1 / ((⌊x⌋₊ : ℕ) : ℝ) ≤ -E := by
      rw [show -1 / ((⌊x⌋₊ : ℕ) : ℝ) =
        -(1 / ((⌊x⌋₊ : ℕ) : ℝ)) by ring]
      exact neg_le_neg hEupper
    have hnegEupper : -E ≤ 1 / ((⌊x⌋₊ : ℕ) : ℝ) := by
      have h := neg_le_neg hElower
      rw [neg_neg] at h
      simpa only [neg_div, neg_neg] using h
    constructor
    · calc
        gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) -
            (1 / ((⌊x⌋₊ : ℕ) : ℝ) +
              1 / (((⌊x⌋₊ : ℕ) : ℝ) - 1)) ≤
            gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) - E +
              d * (Real.log (((⌊x⌋₊ : ℕ) : ℝ) - 1) -
                Real.log ((⌊x⌋₊ : ℕ) : ℝ)) := by
          calc
            gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) -
                (1 / ((⌊x⌋₊ : ℕ) : ℝ) +
                  1 / (((⌊x⌋₊ : ℕ) : ℝ) - 1)) =
                gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) +
                  (-1 / ((⌊x⌋₊ : ℕ) : ℝ)) +
                  (-1 / (((⌊x⌋₊ : ℕ) : ℝ) - 1)) := by ring
            _ ≤ gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) + (-E) +
                d * (Real.log (((⌊x⌋₊ : ℕ) : ℝ) - 1) -
                  Real.log ((⌊x⌋₊ : ℕ) : ℝ)) :=
              add_le_add (add_le_add le_rfl hnegE) hcorrection
            _ = gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) - E +
                d * (Real.log (((⌊x⌋₊ : ℕ) : ℝ) - 1) -
                  Real.log ((⌊x⌋₊ : ℕ) : ℝ)) := by ring
        _ ≤ gammaStirlingRemainder x := hrLower
    · calc
        gammaStirlingRemainder x ≤
            gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) - E := hrUpper
        _ ≤ gammaStirlingRemainder ((⌊x⌋₊ : ℕ) : ℝ) +
            1 / ((⌊x⌋₊ : ℕ) : ℝ) := by
          simpa [sub_eq_add_neg, add_comm] using
            add_le_add_left hnegEupper
              (gammaStirlingRemainder (((⌊x⌋₊ : ℕ) : ℝ)))

private lemma gammaStirlingRemainder_nat_bounds (n : ℕ) (hn : n ≠ 0) :
    0 ≤ gammaStirlingRemainder (n : ℝ) ∧ gammaStirlingRemainder (n : ℝ) ≤ 1 / n := by
  constructor
  · rw [gammaStirlingRemainder_nat n hn]
    have h := Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn)
    rw [Real.log_sqrt Real.pi_pos.le] at h
    linarith
  · let f (k : ℕ) := gammaStirlingRemainder ((k + 1 : ℕ) : ℝ) - 1 / ((k : ℝ) + 1)
    have hmono : Monotone f := by
      apply monotone_nat_of_le_succ
      intro k
      dsimp only [f]
      rw [gammaStirlingRemainder_nat (k + 1) (by omega),
        gammaStirlingRemainder_nat (k + 1 + 1) (by omega)]
      push_cast
      have h := Stirling.log_stirlingSeq_sdiff_le (k + 1)
      push_cast at h
      have hstep : 1 / (12 * ((k : ℝ) + 1) * (k + 1 + 1)) ≤
          1 / (k + 1) - 1 / (k + 1 + 1) := by
        field_simp
        nlinarith
      linarith
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlim : Tendsto f atTop (𝓝 0) := by
      simpa [f, Function.comp_def] using
        (gammaStirlingRemainder_nat_tendsto.comp (tendsto_add_atTop_nat 1)).sub hinv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa [f] using (sub_nonpos.mp (hmono.ge_of_tendsto hlim k))

private lemma gammaStirlingRemainder_abs_le {x : ℝ} (hx : 3 ≤ x) :
    |gammaStirlingRemainder x| ≤ 4 / x := by
  let n := ⌊x⌋₊
  have hn : 3 ≤ n := (Nat.le_floor_iff (by linarith)).2 hx
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have h₁ : 1 / (n : ℝ) ≤ 2 / x := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  have h₂ : 1 / ((n : ℝ) - 1) ≤ 2 / x := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  obtain ⟨hlo, hhi⟩ := gammaStirlingRemainder_nat_bounds n (by omega)
  have h := gammaStirlingRemainder_floor_bounds x hx
  dsimp [n] at h₁ h₂ hlo hhi
  rw [abs_le, show (4 : ℝ) / x = 2 / x + 2 / x by ring]
  constructor <;> linarith [h.1, h.2]

/-- Full real-Gamma Stirling remainder along every sequence tending to
infinity.  This project-local analytic kernel is stronger than the bounded
remainder needed for ray growth and strong enough for moving Gamma ratios.
-/
theorem logGamma_stirling_remainder_tendsto
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) :
    Tendsto
      (fun n : ℕ =>
        Real.log (Real.Gamma (x n)) -
          ((x n - 1 / 2) * Real.log (x n) - x n +
            (1 / 2) * Real.log (2 * Real.pi)))
      atTop (𝓝 0) := by
  change Tendsto (fun j => gammaStirlingRemainder (x j)) atTop (nhds 0)
  apply squeeze_zero_norm' _
    (tendsto_const_nhds.div_atTop hx : Tendsto (fun n => 4 / x n) atTop (𝓝 0))
  filter_upwards [hx.eventually_ge_atTop 3] with n hn
  exact gammaStirlingRemainder_abs_le hn

private lemma isBigO_one_of_eventually_abs_le
    {f : ℕ → ℝ} {C : ℝ} (hf : ∀ᶠ n in atTop, |f n| ≤ C) :
    f =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, ?_⟩
  filter_upwards [hf] with n hn
  simpa using hn.trans (le_max_left C 0)

/-- The same error bound applies to every shift in `[-C, C]`. -/
theorem logGamma_stirling_shifted_bound {C y a : ℝ}
    (ha : |a| ≤ C) (hy : max 6 (2 * C) ≤ y) :
    |Real.log (Real.Gamma (y + a)) -
      ((y + a - 1 / 2) * Real.log y - y + (1 / 2) * Real.log (2 * Real.pi))| ≤
      (8 + C ^ 2 + C) / y := by
  set x := y + a
  have hy₀ := (le_max_left _ _).trans hy
  have hyC := (le_max_right _ _).trans hy
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  have hypos : 0 < y := by linarith
  have hx : 3 ≤ x := by dsimp [x]; linarith
  have hxpos : 0 < x := by linarith
  have hhalf : y ≤ 2 * x := by dsimp [x]; linarith
  have hR : |gammaStirlingRemainder x| ≤ 8 / y := by
    apply (gammaStirlingRemainder_abs_le hx).trans
    exact (div_le_div_iff₀ hxpos hypos).2 (by linarith)
  have hup : Real.log x - Real.log y ≤ a / y := by
    rw [← Real.log_div hxpos.ne' hypos.ne']
    calc
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
      _ = _ := by dsimp [x]; field_simp; ring
  have hlo : a / x ≤ Real.log x - Real.log y := by
    rw [← Real.log_div hxpos.ne' hypos.ne']
    calc
      _ = 1 - (x / y)⁻¹ := by field_simp; dsimp [x]; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hxpos hypos)
  let δ := (x - 1 / 2) * (Real.log x - Real.log y) - a
  have hδ : |δ| ≤ (C ^ 2 + C) / y := by
    have hcoef : 0 ≤ x - 1 / 2 := by linarith
    rw [abs_le]
    constructor
    · calc
        -((C ^ 2 + C) / y) ≤ -(a / (2 * x)) := by
          rw [neg_le_neg_iff]
          apply (div_le_div_iff₀ (by positivity) hypos).2
          nlinarith [mul_le_mul_of_nonneg_right hau hypos.le,
            mul_le_mul_of_nonneg_left hhalf ((abs_nonneg _).trans ha),
            mul_nonneg (sq_nonneg C) hxpos.le]
        _ = (x - 1 / 2) * (a / x) - a := by field_simp; ring
        _ ≤ δ := sub_le_sub_right (mul_le_mul_of_nonneg_left hlo hcoef) _
    · calc
        δ ≤ (x - 1 / 2) * (a / y) - a :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hup hcoef) _
        _ = (a ^ 2 - a / 2) / y := by dsimp [x]; field_simp; ring
        _ ≤ _ := by
          apply (div_le_div_iff_of_pos_right hypos).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hau) (show 0 ≤ C + a by linarith)]
  calc
    _ = |gammaStirlingRemainder x + δ| := by
      congr 1
      dsimp [gammaStirlingRemainder, δ, x]
      ring
    _ ≤ |gammaStirlingRemainder x| + |δ| := abs_add_le _ _
    _ ≤ _ := (add_le_add hR hδ).trans_eq (by ring)

/-- Uniform shifted Stirling expansion from paper equation `eq:uniform-stirling`. -/
theorem logGamma_stirling_shifted_error
    (y a : ℕ → ℝ) (hy : Tendsto y atTop atTop)
    (ha : ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C) :
    (fun n => Real.log (Real.Gamma (y n + a n)) -
      ((y n + a n - 1 / 2) * Real.log (y n) - y n + (1 / 2) * Real.log (2 * Real.pi)))
      =O[atTop] (fun n => 1 / y n) := by
  obtain ⟨C, hC⟩ := ha
  apply IsBigO.of_bound (8 + C ^ 2 + C)
  filter_upwards [hC, hy.eventually_ge_atTop (max 6 (2 * C))] with n han hn
  have hypos : 0 < y n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) ((le_max_left _ _).trans hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hypos), ← div_eq_mul_one_div]
  exact logGamma_stirling_shifted_bound han hn

/-- Bounded remainder after omitting the constant term, as used for KT ray growth. -/
theorem logGamma_stirling_bounded_shift
    (y a : ℕ → ℝ) (hy : Tendsto y atTop atTop)
    (ha : ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C) :
    (fun n : ℕ =>
      Real.log (Real.Gamma (y n + a n)) -
        ((y n + a n - 1 / 2) * Real.log (y n) - y n))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  have h := (logGamma_stirling_shifted_error y a hy ha).trans_tendsto
    (tendsto_const_nhds.div_atTop hy)
  apply ((h.add_const ((1 / 2 : ℝ) * Real.log (2 * Real.pi))).isBigO_one ℝ).congr
  · intro n
    ring
  · intro n
    rfl

private lemma tendsto_mul_log_one_add_div
    (y a : ℕ → ℝ) (A : ℝ) (hy : Tendsto y atTop atTop)
    (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => y n * Real.log (1 + a n / y n)) atTop (𝓝 A) := by
  let u : ℕ → ℝ := fun n => a n / y n
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_eq_mul_inv] using
      ha.mul (tendsto_inv_atTop_zero.comp hy)
  have hu₁ : Tendsto (fun n => 1 + u n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hu
  have herr : (fun n => Real.log (1 + u n) - u n) =o[atTop] u := by
    apply ((Real.hasDerivAt_log one_ne_zero).isLittleO.comp_tendsto hu₁).congr
    · intro n
      simp [u]
    · intro n
      simp [u]
  have hyu : Tendsto (fun n => y n * u n) atTop (𝓝 A) := by
    apply ha.congr'
    filter_upwards [hy.eventually_gt_atTop 0] with n hn
    dsimp [u]
    field_simp [hn.ne']
  have herror : Tendsto
      (fun n => y n * (Real.log (1 + u n) - u n)) atTop (𝓝 0) :=
    ((isBigO_refl y atTop).mul_isLittleO herr).tendsto_zero_of_tendsto hyu
  have h := hyu.add herror
  rw [add_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun n => by
    simp only [u]
    ring

/-- Gamma-ratio asymptotics with both moving shifts and the limiting filter
made explicit.

Proof: expand both shifted logarithms using the vanishing Stirling remainder
and take the exponential of their difference.

Paper: `app:kt-asymptotics`.
-/
theorem Gamma_ratio_tendsto
    (y a b : ℕ → ℝ) (aLimit bLimit : ℝ)
    (hy : Tendsto y atTop atTop)
    (ha : Tendsto a atTop (𝓝 aLimit))
    (hb : Tendsto b atTop (𝓝 bLimit)) :
    Tendsto
      (fun n : ℕ =>
        Real.Gamma (y n + a n) /
          (Real.Gamma (y n + b n) *
            Real.rpow (y n) (a n - b n)))
      atTop (𝓝 1) := by
  have hya : Tendsto (fun n => y n + a n) atTop atTop :=
    hy.atTop_add ha
  have hyb : Tendsto (fun n => y n + b n) atTop atTop :=
    hy.atTop_add hb
  let rA : ℕ → ℝ := fun n =>
    Real.log (Real.Gamma (y n + a n)) -
      ((y n + a n - 1 / 2) * Real.log (y n + a n) -
        (y n + a n) + (1 / 2) * Real.log (2 * Real.pi))
  let rB : ℕ → ℝ := fun n =>
    Real.log (Real.Gamma (y n + b n)) -
      ((y n + b n - 1 / 2) * Real.log (y n + b n) -
        (y n + b n) + (1 / 2) * Real.log (2 * Real.pi))
  have hrA : Tendsto rA atTop (𝓝 0) := by
    simpa [rA] using logGamma_stirling_remainder_tendsto
      (fun n => y n + a n) hya
  have hrB : Tendsto rB atTop (𝓝 0) := by
    simpa [rB] using logGamma_stirling_remainder_tendsto
      (fun n => y n + b n) hyb
  have correction (c : ℕ → ℝ) (cLimit : ℝ)
      (hc : Tendsto c atTop (𝓝 cLimit)) :
      Tendsto
        (fun n => (y n + c n - 1 / 2) * Real.log (1 + c n / y n) - c n)
        atTop (𝓝 0) := by
    have hcu : Tendsto (fun n => c n / y n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hc.mul (tendsto_inv_atTop_zero.comp hy)
    have hcu₁ : Tendsto (fun n => 1 + c n / y n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hcu
    have hlog : Tendsto (fun n => Real.log (1 + c n / y n)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hcu₁
      rw [Real.log_one] at h
      exact h.congr' (Filter.Eventually.of_forall fun _ => rfl)
    have hhalf : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) :=
      tendsto_const_nhds
    have hsmall := (hc.sub hhalf).mul hlog
    have h := ((tendsto_mul_log_one_add_div y c cLimit hy hc).sub hc).add hsmall
    convert h using 1
    all_goals ring_nf
  have hcorrA := correction a aLimit ha
  have hcorrB := correction b bLimit hb
  have hmain := (hrA.sub hrB).add (hcorrA.sub hcorrB)
  have hypos : ∀ᶠ n in atTop, 0 < y n := hy.eventually_gt_atTop 0
  have hyapos : ∀ᶠ n in atTop, 0 < y n + a n := hya.eventually_gt_atTop 0
  have hybpos : ∀ᶠ n in atTop, 0 < y n + b n := hyb.eventually_gt_atTop 0
  have hlog : Tendsto
      (fun n => Real.log (Real.Gamma (y n + a n)) -
        Real.log (Real.Gamma (y n + b n)) -
        (a n - b n) * Real.log (y n)) atTop (𝓝 0) := by
    have hmain' : Tendsto
        (fun x => rA x - rB x +
          ((y x + a x - 1 / 2) * Real.log (1 + a x / y x) - a x -
            ((y x + b x - 1 / 2) * Real.log (1 + b x / y x) - b x)))
        atTop (𝓝 0) := by simpa using hmain
    apply hmain'.congr'
    filter_upwards [hypos, hyapos, hybpos] with n hyn hyan hybn
    simp only [rA, rB]
    have hfacA : y n + a n = y n * (1 + a n / y n) := by field_simp
    have hfacB : y n + b n = y n * (1 + b n / y n) := by field_simp
    have hposA : 0 < 1 + a n / y n := by
      rw [← mul_pos_iff_of_pos_left hyn, ← hfacA]
      exact hyan
    have hposB : 0 < 1 + b n / y n := by
      rw [← mul_pos_iff_of_pos_left hyn, ← hfacB]
      exact hybn
    rw [hfacA, hfacB, Real.log_mul hyn.ne' hposA.ne',
      Real.log_mul hyn.ne' hposB.ne']
    field_simp [hyn.ne']
    all_goals ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  have hexp' : Tendsto
      (fun n => Real.exp (Real.log (Real.Gamma (y n + a n)) -
        Real.log (Real.Gamma (y n + b n)) -
        (a n - b n) * Real.log (y n))) atTop (𝓝 1) := by
    rw [Real.exp_zero] at hexp
    exact hexp.congr' (Filter.Eventually.of_forall fun _ => rfl)
  apply hexp'.congr'
  filter_upwards [hypos, hyapos, hybpos] with n hyn hyan hybn
  have hga := Real.Gamma_pos_of_pos hyan
  have hgb := Real.Gamma_pos_of_pos hybn
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hga,
    Real.exp_log hgb]
  change _ = Real.Gamma (y n + a n) /
    (Real.Gamma (y n + b n) * Real.rpow (y n) (a n - b n))
  have hrpow := Real.rpow_def_of_pos hyn (a n - b n)
  change Real.rpow (y n) (a n - b n) =
    Real.exp (Real.log (y n) * (a n - b n)) at hrpow
  rw [hrpow]
  rw [mul_comm (a n - b n) (Real.log (y n))]
  ring

/-- The derivative of the KT exponential rate on its open domain.

Proof: differentiate the two `x log x` terms, cancel the constants,
and rewrite the half log-ratio as `Real.artanh`.
-/
theorem ktRate_hasDerivAt
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt ktRate (Real.artanh s) s := by
  have hp : 1 + s ≠ 0 := ne_of_gt (by linarith [hs.1])
  have hm : 1 - s ≠ 0 := ne_of_gt (by linarith [hs.2])
  have hu : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) s := by
    simpa [Function.comp_def, Pi.add_apply, div_eq_mul_inv] using
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).div_const 2
  have hv : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) s := by
    simpa [Function.comp_def, Pi.sub_apply, div_eq_mul_inv] using
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const 2
  have hlp : HasDerivAt (fun x : ℝ => Real.log (1 + x))
      (1 / (1 + s)) s := by
    simpa [Function.comp_def, Pi.add_apply, div_eq_mul_inv] using
      (Real.hasDerivAt_log hp).comp s
        ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s))
  have hlm : HasDerivAt (fun x : ℝ => Real.log (1 - x))
      (-(1 / (1 - s))) s := by
    simpa [Function.comp_def, Pi.sub_apply, div_eq_mul_inv] using
      (Real.hasDerivAt_log hm).comp s
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
  have hsum := hu.mul hlp |>.add (hv.mul hlm)
  have hartanh := Real.artanh_eq_half_log
    (show s ∈ Set.Icc (-1 : ℝ) 1 by exact ⟨hs.1.le, hs.2.le⟩)
  rw [Real.log_div (ne_of_gt (by linarith [hs.1]))
    (ne_of_gt (by linarith [hs.2]))] at hartanh
  unfold ktRate
  apply hsum.congr_deriv
  rw [hartanh]
  field_simp
  ring

/-- The KT rate is strictly increasing on the positive reachable ray.
-/
theorem ktRate_strictMonoOn :
    StrictMonoOn ktRate (Set.Ioo (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1)
  · intro x hx
    exact (ktRate_hasDerivAt ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hx
    rw [(ktRate_hasDerivAt ⟨by linarith [hx'.1], hx'.2⟩).deriv]
    exact Real.artanh_pos hx'

/-- Every strictly positive interior ray has a positive exponential rate.
-/
theorem ktRate_pos
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ktRate s := by
  have hstrict : StrictMonoOn ktRate (Set.Icc (0 : ℝ) s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) s)
    · intro x hx
      exact (ktRate_hasDerivAt
        ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) s := by simpa using hx
      rw [(ktRate_hasDerivAt
        ⟨by linarith [hx'.1], by linarith [hx'.2, hs.2]⟩).deriv]
      exact Real.artanh_pos ⟨hx'.1, by linarith [hx'.2, hs.2]⟩
  have h := hstrict
    (show (0 : ℝ) ∈ Set.Icc 0 s by exact ⟨le_rfl, hs.1.le⟩)
    (show s ∈ Set.Icc 0 s by exact ⟨hs.1.le, le_rfl⟩) hs.1
  simpa [ktRate] using h

private lemma bounded_div_nat_tendsto
    (b : ℕ → ℝ) (hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C) :
    Tendsto (fun t => b t / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨_, hbC⟩ := hb
  have hbO := isBigO_one_of_eventually_abs_le hbC
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using
    (hbO.mul (isBigO_refl (fun t : ℕ => ((t : ℝ))⁻¹) atTop)).trans_tendsto
      (by simpa using hinv)

/-- Filter-precise KT ray growth for every eventually bounded additive
perturbation.  Subtracting the displayed main term leaves an `O(1)` sequence.

Proof: substitute the Gamma formula for `ktPrediction`; the two Gamma
arguments are affine functions of `t` with bounded shifts.  Apply
`logGamma_stirling_bounded_shift`, collect the entropy terms into `ktRate`,
and keep the `-(1/2) log t` contribution.

Paper: `eq:kt-growth`.
-/
theorem ktPrediction_log_ray_growth
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (b : ℕ → ℝ) (hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C) :
    (fun t : ℕ =>
      Real.log (ktPrediction t ε (s * (t : ℝ) + b t)) -
        ((t : ℝ) * ktRate s - (1 / 2) * Real.log (t : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  let α : ℝ := (1 + s) / 2
  let β : ℝ := (1 - s) / 2
  let P : ℕ → ℝ := fun t => α * (t : ℝ)
  let M : ℕ → ℝ := fun t => β * (t : ℝ)
  let aP : ℕ → ℝ := fun t => b t / 2
  let aM : ℕ → ℝ := fun t => -b t / 2
  let q : ℕ → ℝ := fun t => s * (t : ℝ) + b t
  let ratio : ℕ → ℝ := fun t => s + b t / (t : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith [hs.1]
  have hβ : 0 < β := by dsimp [β]; linarith [hs.2]
  have hP : Tendsto P atTop atTop := by
    exact Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  have hM : Tendsto M atTop atTop := by
    exact Tendsto.const_mul_atTop hβ tendsto_natCast_atTop_atTop
  have haP : ∃ C : ℝ, ∀ᶠ t in atTop, |aP t| ≤ C := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨C, hC.mono fun t ht => ?_⟩
    calc
      |aP t| = |b t| / 2 := by simp [aP, abs_div]
      _ ≤ |b t| := by nlinarith [abs_nonneg (b t)]
      _ ≤ C := ht
  have haM : ∃ C : ℝ, ∀ᶠ t in atTop, |aM t| ≤ C := by
    simpa only [aP, aM, abs_div, abs_neg] using haP
  let rP : ℕ → ℝ := fun t =>
    Real.log (Real.Gamma (P t + aP t)) -
      ((P t + aP t - 1 / 2) * Real.log (P t) - P t)
  let rM : ℕ → ℝ := fun t =>
    Real.log (Real.Gamma (M t + aM t)) -
      ((M t + aM t - 1 / 2) * Real.log (M t) - M t)
  let rD : ℕ → ℝ := fun t =>
    Real.log (Real.Gamma (t : ℝ)) -
      (((t : ℝ) - 1 / 2) * Real.log (t : ℝ) - (t : ℝ))
  have hrP : rP =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    simpa [rP] using logGamma_stirling_bounded_shift P aP hP haP
  have hrM : rM =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    simpa [rM] using logGamma_stirling_bounded_shift M aM hM haM
  have hrD : rD =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    simpa [rD] using logGamma_stirling_bounded_shift
      (fun t : ℕ => (t : ℝ)) (fun _ => 0)
      tendsto_natCast_atTop_atTop ⟨0, Filter.Eventually.of_forall (by simp)⟩
  obtain ⟨Cb, hbC⟩ := hb
  have hbO := isBigO_one_of_eventually_abs_le hbC
  let κ : ℝ := (Real.log α - Real.log β) / 2
  let d : ℝ := -(1 / 2) * (Real.log α + Real.log β)
  have hbd : (fun t => κ * b t + d) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (hbO.const_mul_left κ).add (tendsto_const_nhds.isBigO_one ℝ)
  have hshift : (fun t =>
      (aP t - 1 / 2) * Real.log α +
        (aM t - 1 / 2) * Real.log β)
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply hbd.congr
    · intro t
      simp only [aP, aM, κ, d]
      ring
    · intro t
      rfl
  have hbdiv := bounded_div_nat_tendsto b ⟨Cb, hbC⟩
  have hratio : Tendsto ratio atTop (𝓝 s) := by
    have hsconst : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    have h := hsconst.add hbdiv
    simpa [ratio] using h
  have hlogratio : Tendsto (fun t => Real.log (ratio t)) atTop
      (𝓝 (Real.log s)) := by
    have h := (Real.continuousAt_log hs.1.ne').tendsto.comp hratio
    exact h.congr' (Filter.Eventually.of_forall fun _ => rfl)
  have hlogratioO := hlogratio.isBigO_one ℝ
  let d₀ : ℝ := Real.log ε - Real.log Real.pi - Real.log 2
  have hd₀ : (fun _ : ℕ => d₀) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    tendsto_const_nhds.isBigO_one ℝ
  have htotal := ((hrP.add hrM).sub hrD).add hshift |>.add hlogratioO |>.add hd₀
  apply htotal.congr'
  · have hratioPos : ∀ᶠ t in atTop, 0 < ratio t :=
      hratio.eventually_const_lt hs.1
    have hratioLt : ∀ᶠ t in atTop, ratio t < 1 :=
      hratio.eventually_lt_const hs.2
    filter_upwards [eventually_ge_atTop 1, hratioPos, hratioLt] with t ht hrtpos hrtlt
    have htpos : (0 : ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt ht)
    have hqratio : q t / (t : ℝ) = ratio t := by
      simp only [q, ratio]
      field_simp
    have hq : q t = (t : ℝ) * ratio t := by
      calc
        q t = ratio t * (t : ℝ) := (div_eq_iff htpos.ne').mp hqratio
        _ = (t : ℝ) * ratio t := mul_comm _ _
    have hqpos : 0 < q t := by rw [hq]; positivity
    have hPpos : 0 < P t := by dsimp [P]; positivity
    have hMpos : 0 < M t := by dsimp [M]; positivity
    have hParg : 0 < P t + aP t := by
      dsimp [P, aP, α, q] at *
      rw [hq] at hqpos
      nlinarith
    have hMarg : 0 < M t + aM t := by
      dsimp [M, aM, β, q, ratio] at *
      nlinarith
    have hΓP := Real.Gamma_pos_of_pos hParg
    have hΓM := Real.Gamma_pos_of_pos hMarg
    have hΓD := Real.Gamma_pos_of_pos htpos
    have hpow : 0 < (2 : ℝ) ^ (t - 1) := pow_pos (by norm_num) _
    have hpred : ktPrediction t ε (q t) =
        ratio t * (ε * (2 : ℝ) ^ (t - 1) *
          (Real.Gamma (P t + aP t) * Real.Gamma (M t + aM t)) /
            (Real.pi * Real.Gamma (t : ℝ))) := by
      simp only [ktPrediction, ktPotential]
      rw [Nat.cast_sub ht]
      simp only [Nat.cast_one]
      rw [hqratio]
      have hplus : ((t : ℝ) - 1 + 1 + q t) / 2 = P t + aP t := by
        simp only [P, aP, α, q]
        ring
      have hminus : ((t : ℝ) - 1 + 1 - q t) / 2 = M t + aM t := by
        simp only [M, aM, β, q]
        ring
      rw [hplus, hminus]
      ring_nf
    have hrest : 0 < ε * (2 : ℝ) ^ (t - 1) *
        (Real.Gamma (P t + aP t) * Real.Gamma (M t + aM t)) /
          (Real.pi * Real.Gamma (t : ℝ)) := by positivity
    rw [show s * (t : ℝ) + b t = q t by rfl, hpred]
    rw [Real.log_mul hrtpos.ne' hrest.ne',
      Real.log_div (mul_ne_zero (mul_ne_zero hε.ne' hpow.ne')
        (mul_ne_zero hΓP.ne' hΓM.ne'))
        (mul_ne_zero Real.pi_ne_zero hΓD.ne'),
      Real.log_mul (mul_ne_zero hε.ne' hpow.ne')
        (mul_ne_zero hΓP.ne' hΓM.ne'),
      Real.log_mul hε.ne' hpow.ne',
      Real.log_mul hΓP.ne' hΓM.ne',
      Real.log_mul Real.pi_ne_zero hΓD.ne', Real.log_pow]
    simp only [rP, rM, rD]
    rw [show Real.log (P t) = Real.log α + Real.log (t : ℝ) by
        rw [show P t = α * (t : ℝ) by rfl, Real.log_mul hα.ne' htpos.ne'],
      show Real.log (M t) = Real.log β + Real.log (t : ℝ) by
        rw [show M t = β * (t : ℝ) by rfl, Real.log_mul hβ.ne' htpos.ne']]
    have hαlog : Real.log α = Real.log (1 + s) - Real.log 2 := by
      rw [show α = (1 + s) / 2 by rfl,
        Real.log_div (ne_of_gt (by linarith [hs.1])) (by norm_num)]
    have hβlog : Real.log β = Real.log (1 - s) - Real.log 2 := by
      rw [show β = (1 - s) / 2 by rfl,
        Real.log_div (ne_of_gt (by linarith [hs.2])) (by norm_num)]
    rw [hαlog, hβlog, Nat.cast_sub ht]
    simp only [aP, aM, P, M, α, β, d₀, ktRate]
    push_cast
    ring
  · exact Filter.Eventually.of_forall fun _ => rfl

private lemma ktPrediction_pos_of_ray
    {t : ℕ} {ε state : ℝ} (hε : 0 < ε) (ht : 1 ≤ t)
    (hstate : 0 < state) (hstateLt : state < (t : ℝ)) :
    0 < ktPrediction t ε state := by
  unfold ktPrediction
  apply mul_pos (div_pos hstate (by exact_mod_cast Nat.zero_lt_of_lt ht))
  unfold ktPotential
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    rw [Nat.cast_sub ht]
    norm_num
  rw [hcast]
  have hplus : 0 < ((t : ℝ) + state) / 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_of_lt ht
    positivity
  have hminus : 0 < ((t : ℝ) - state) / 2 := by linarith
  have hΓplus := Real.Gamma_pos_of_pos hplus
  have hΓminus := Real.Gamma_pos_of_pos hminus
  have hΓt := Real.Gamma_pos_of_pos
    (show (0 : ℝ) < t by exact_mod_cast Nat.zero_lt_of_lt ht)
  positivity

/-- Two-sided exponential-over-square-root bounds extracted from KT ray
growth.  All quantifiers, including the endowment and eventual filter, are
explicit.

Proof: turn the `O(1)` conclusion of
`ktPrediction_log_ray_growth` into a uniform absolute bound, exponentiate,
and use eventual positivity of the KT prediction.
-/
theorem ktPrediction_ray_bounds
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (b : ℕ → ℝ) (hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ t : ℕ in atTop,
        c * ε * Real.exp ((t : ℝ) * ktRate s) /
              Real.sqrt (t : ℝ) ≤
            ktPrediction t ε (s * (t : ℝ) + b t) ∧
          ktPrediction t ε (s * (t : ℝ) + b t) ≤
            C * ε * Real.exp ((t : ℝ) * ktRate s) /
              Real.sqrt (t : ℝ) := by
  have hgrowth := ktPrediction_log_ray_growth hε hs b hb
  rw [Asymptotics.isBigO_iff] at hgrowth
  obtain ⟨K, hK⟩ := hgrowth
  let c := Real.exp (-K) / ε
  let C := Real.exp K / ε
  refine ⟨c, C, div_pos (Real.exp_pos _) hε, div_pos (Real.exp_pos _) hε, ?_⟩
  have hbdiv := bounded_div_nat_tendsto b hb
  have hratio : Tendsto (fun t => s + b t / (t : ℝ)) atTop (𝓝 s) := by
    have hsconst : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    simpa using hsconst.add hbdiv
  have hratioPos : ∀ᶠ t in atTop, 0 < s + b t / (t : ℝ) :=
    hratio.eventually_const_lt hs.1
  have hratioLt : ∀ᶠ t in atTop, s + b t / (t : ℝ) < 1 :=
    hratio.eventually_lt_const hs.2
  filter_upwards [hK, eventually_ge_atTop 1, hratioPos, hratioLt]
    with t hKt ht hrtpos hrtlt
  have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_of_lt ht
  let state := s * (t : ℝ) + b t
  have hstate : state = (t : ℝ) * (s + b t / (t : ℝ)) := by
    dsimp [state]
    field_simp
  have hstatepos : 0 < state := by rw [hstate]; positivity
  have hstateLt : state < (t : ℝ) := by rw [hstate]; nlinarith
  have hpredpos := ktPrediction_pos_of_ray hε ht hstatepos hstateLt
  let main : ℝ := (t : ℝ) * ktRate s - (1 / 2) * Real.log (t : ℝ)
  have habs : |Real.log (ktPrediction t ε state) - main| ≤ K := by
    simpa [state, main] using hKt
  have hsqrtpos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 htpos
  have hexpmain : Real.exp main =
      Real.exp ((t : ℝ) * ktRate s) / Real.sqrt (t : ℝ) := by
    dsimp [main]
    rw [show (1 / 2 : ℝ) * Real.log (t : ℝ) =
        Real.log (Real.sqrt (t : ℝ)) by
      rw [Real.log_sqrt htpos.le]
      ring,
      Real.exp_sub, Real.exp_log hsqrtpos]
  have hlower : main - K ≤ Real.log (ktPrediction t ε state) := by
    linarith [abs_le.mp habs |>.1]
  have hupper : Real.log (ktPrediction t ε state) ≤ main + K := by
    linarith [abs_le.mp habs |>.2]
  constructor
  · change c * ε * Real.exp ((t : ℝ) * ktRate s) /
        Real.sqrt (t : ℝ) ≤ ktPrediction t ε state
    calc
      c * ε * Real.exp ((t : ℝ) * ktRate s) / Real.sqrt (t : ℝ) =
          Real.exp (main - K) := by
        dsimp [c]
        rw [Real.exp_neg, Real.exp_sub, hexpmain]
        field_simp [hε.ne', Real.exp_ne_zero, hsqrtpos.ne']
      _ ≤ Real.exp (Real.log (ktPrediction t ε state)) := Real.exp_le_exp.mpr hlower
      _ = ktPrediction t ε state := Real.exp_log hpredpos
  · change ktPrediction t ε state ≤
        C * ε * Real.exp ((t : ℝ) * ktRate s) / Real.sqrt (t : ℝ)
    calc
      ktPrediction t ε state = Real.exp (Real.log (ktPrediction t ε state)) :=
        (Real.exp_log hpredpos).symm
      _ ≤ Real.exp (main + K) := Real.exp_le_exp.mpr hupper
      _ = C * ε * Real.exp ((t : ℝ) * ktRate s) / Real.sqrt (t : ℝ) := by
        rw [Real.exp_add, hexpmain]
        dsimp [C]
        field_simp [hε.ne', Real.exp_ne_zero, hsqrtpos.ne']

/-- A fixed additive state shift has a nonvanishing multiplicative effect.
The two error sequences and both of their convergence filters are explicit.

Proof: write the quotient using `ktPrediction` and cancel common
factors.  Apply `Gamma_ratio_tendsto` to each Gamma quotient and combine the
powers; the remaining exponent is `(b₁-b₂) artanh s`.

Paper: `app:kt-asymptotics`.
-/
theorem ktPrediction_shift_ratio_tendsto
    {ε s b₁ b₂ : ℝ} (hε : 0 < ε)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (error₁ error₂ : ℕ → ℝ)
    (herror₁ : Tendsto error₁ atTop (𝓝 0))
    (herror₂ : Tendsto error₂ atTop (𝓝 0)) :
    Tendsto
      (fun t : ℕ =>
        ktPrediction t ε (s * (t : ℝ) + b₁ + error₁ t) /
          ktPrediction t ε (s * (t : ℝ) + b₂ + error₂ t))
      atTop (𝓝 (Real.exp ((b₁ - b₂) * Real.artanh s))) := by
  let α : ℝ := (1 + s) / 2
  let β : ℝ := (1 - s) / 2
  let P : ℕ → ℝ := fun t => α * (t : ℝ)
  let M : ℕ → ℝ := fun t => β * (t : ℝ)
  let ap₁ : ℕ → ℝ := fun t => (b₁ + error₁ t) / 2
  let ap₂ : ℕ → ℝ := fun t => (b₂ + error₂ t) / 2
  let am₁ : ℕ → ℝ := fun t => -(b₁ + error₁ t) / 2
  let am₂ : ℕ → ℝ := fun t => -(b₂ + error₂ t) / 2
  let d : ℕ → ℝ := fun t => ap₁ t - ap₂ t
  let u₁ : ℕ → ℝ := fun t => s + (b₁ + error₁ t) / (t : ℝ)
  let u₂ : ℕ → ℝ := fun t => s + (b₂ + error₂ t) / (t : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith [hs.1]
  have hβ : 0 < β := by dsimp [β]; linarith [hs.2]
  have hP : Tendsto P atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  have hM : Tendsto M atTop atTop :=
    Tendsto.const_mul_atTop hβ tendsto_natCast_atTop_atTop
  have hap₁ : Tendsto ap₁ atTop (𝓝 (b₁ / 2)) := by
    simpa [ap₁] using (tendsto_const_nhds.add herror₁).div_const 2
  have hap₂ : Tendsto ap₂ atTop (𝓝 (b₂ / 2)) := by
    simpa [ap₂] using (tendsto_const_nhds.add herror₂).div_const 2
  have ham₁ : Tendsto am₁ atTop (𝓝 (-b₁ / 2)) := by
    simpa [am₁] using (tendsto_const_nhds.add herror₁).neg.div_const 2
  have ham₂ : Tendsto am₂ atTop (𝓝 (-b₂ / 2)) := by
    simpa [am₂] using (tendsto_const_nhds.add herror₂).neg.div_const 2
  have hd : Tendsto d atTop (𝓝 ((b₁ - b₂) / 2)) := by
    have h := hap₁.sub hap₂
    have hlim : b₁ / 2 - b₂ / 2 = (b₁ - b₂) / 2 := by ring
    rw [← hlim]
    exact h.congr' (Filter.Eventually.of_forall fun _ => rfl)
  let Rp : ℕ → ℝ := fun t =>
    Real.Gamma (P t + ap₁ t) /
      (Real.Gamma (P t + ap₂ t) * Real.rpow (P t) (ap₁ t - ap₂ t))
  let Rm : ℕ → ℝ := fun t =>
    Real.Gamma (M t + am₁ t) /
      (Real.Gamma (M t + am₂ t) * Real.rpow (M t) (am₁ t - am₂ t))
  have hRp : Tendsto Rp atTop (𝓝 1) := by
    simpa [Rp] using Gamma_ratio_tendsto P ap₁ ap₂ (b₁ / 2) (b₂ / 2)
      hP hap₁ hap₂
  have hRm : Tendsto Rm atTop (𝓝 1) := by
    simpa [Rm] using Gamma_ratio_tendsto M am₁ am₂ (-b₁ / 2) (-b₂ / 2)
      hM ham₁ ham₂
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu₁ : Tendsto u₁ atTop (𝓝 s) := by
    have he : Tendsto (fun t => b₁ + error₁ t) atTop (𝓝 b₁) := by
      simpa using (tendsto_const_nhds.add herror₁)
    have hsconst : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    have h := hsconst.add (he.mul hinv)
    simpa [u₁, div_eq_mul_inv] using h
  have hu₂ : Tendsto u₂ atTop (𝓝 s) := by
    have he : Tendsto (fun t => b₂ + error₂ t) atTop (𝓝 b₂) := by
      simpa using (tendsto_const_nhds.add herror₂)
    have hsconst : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    have h := hsconst.add (he.mul hinv)
    simpa [u₂, div_eq_mul_inv] using h
  have huRatio : Tendsto (fun t => u₁ t / u₂ t) atTop (𝓝 1) := by
    have h := hu₁.div hu₂ hs.1.ne'
    rw [show (1 : ℝ) = s / s by field_simp [hs.1.ne']]
    exact h.congr' (Filter.Eventually.of_forall fun _ => rfl)
  let base : ℝ := α / β
  have hbase : 0 < base := div_pos hα hβ
  have hpow : Tendsto (fun t => Real.rpow base (d t)) atTop
      (𝓝 (Real.rpow base ((b₁ - b₂) / 2))) := by
    have h := (Real.continuousAt_const_rpow hbase.ne').tendsto.comp hd
    exact h.congr' (Filter.Eventually.of_forall fun _ => rfl)
  let core : ℕ → ℝ := fun t =>
    (u₁ t / u₂ t) * Rp t * Rm t * Real.rpow base (d t)
  have hcore : Tendsto core atTop
      (𝓝 (Real.rpow base ((b₁ - b₂) / 2))) := by
    have h := ((huRatio.mul hRp).mul hRm).mul hpow
    simpa [core] using h
  have hlimit : Real.rpow base ((b₁ - b₂) / 2) =
      Real.exp ((b₁ - b₂) * Real.artanh s) := by
    have hrpow := Real.rpow_def_of_pos hbase ((b₁ - b₂) / 2)
    change Real.rpow base ((b₁ - b₂) / 2) =
      Real.exp (Real.log base * ((b₁ - b₂) / 2)) at hrpow
    rw [hrpow]
    have hartanh := Real.artanh_eq_half_log
      (show s ∈ Set.Icc (-1 : ℝ) 1 by exact ⟨by linarith [hs.1], hs.2.le⟩)
    have hbaseEq : base = (1 + s) / (1 - s) := by
      dsimp [base, α, β]
      field_simp
    rw [hbaseEq, hartanh]
    congr 1
    ring
  rw [hlimit] at hcore
  apply hcore.congr'
  have hu₁pos : ∀ᶠ t in atTop, 0 < u₁ t := hu₁.eventually_const_lt hs.1
  have hu₂pos : ∀ᶠ t in atTop, 0 < u₂ t := hu₂.eventually_const_lt hs.1
  have hu₁lt : ∀ᶠ t in atTop, u₁ t < 1 := hu₁.eventually_lt_const hs.2
  have hu₂lt : ∀ᶠ t in atTop, u₂ t < 1 := hu₂.eventually_lt_const hs.2
  filter_upwards [eventually_ge_atTop 1, hu₁pos, hu₂pos, hu₁lt, hu₂lt]
    with t ht hu1p hu2p hu1l hu2l
  have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_of_lt ht
  have hPpos : 0 < P t := by dsimp [P]; positivity
  have hMpos : 0 < M t := by dsimp [M]; positivity
  let x₁ := s * (t : ℝ) + b₁ + error₁ t
  let x₂ := s * (t : ℝ) + b₂ + error₂ t
  have hx₁ : x₁ = (t : ℝ) * u₁ t := by
    dsimp [x₁, u₁]
    field_simp
    ring
  have hx₂ : x₂ = (t : ℝ) * u₂ t := by
    dsimp [x₂, u₂]
    field_simp
    ring
  have hp₁ : P t + ap₁ t = ((t : ℝ) + x₁) / 2 := by
    simp only [P, ap₁, α, x₁]
    ring
  have hp₂ : P t + ap₂ t = ((t : ℝ) + x₂) / 2 := by
    simp only [P, ap₂, α, x₂]
    ring
  have hm₁ : M t + am₁ t = ((t : ℝ) - x₁) / 2 := by
    simp only [M, am₁, β, x₁]
    ring
  have hm₂ : M t + am₂ t = ((t : ℝ) - x₂) / 2 := by
    simp only [M, am₂, β, x₂]
    ring
  have hp₁pos : 0 < P t + ap₁ t := by rw [hp₁, hx₁]; positivity
  have hp₂pos : 0 < P t + ap₂ t := by rw [hp₂, hx₂]; positivity
  have hm₁pos : 0 < M t + am₁ t := by rw [hm₁, hx₁]; nlinarith
  have hm₂pos : 0 < M t + am₂ t := by rw [hm₂, hx₂]; nlinarith
  have hΓp₁ := Real.Gamma_pos_of_pos hp₁pos
  have hΓp₂ := Real.Gamma_pos_of_pos hp₂pos
  have hΓm₁ := Real.Gamma_pos_of_pos hm₁pos
  have hΓm₂ := Real.Gamma_pos_of_pos hm₂pos
  have hΓt := Real.Gamma_pos_of_pos htpos
  have hpowP := Real.rpow_pos_of_pos hPpos (d t)
  have hpowM := Real.rpow_pos_of_pos hMpos (-d t)
  have hpower : Real.rpow (P t) (d t) * Real.rpow (M t) (-d t) =
      Real.rpow base (d t) := by
    have hneg := Real.rpow_neg hMpos.le (d t)
    change Real.rpow (M t) (-d t) = (Real.rpow (M t) (d t))⁻¹ at hneg
    rw [hneg]
    change Real.rpow (P t) (d t) / Real.rpow (M t) (d t) = _
    have hdiv := Real.div_rpow hPpos.le hMpos.le (d t)
    change Real.rpow (P t / M t) (d t) =
      Real.rpow (P t) (d t) / Real.rpow (M t) (d t) at hdiv
    rw [← hdiv]
    congr 1
    dsimp [P, M, base]
    field_simp
  have hdM : am₁ t - am₂ t = -d t := by
    simp only [am₁, am₂, d, ap₁, ap₂]
    ring
  simp only [core, Rp, Rm]
  rw [hdM, ← hpower]
  have hxdiv₁ : x₁ / (t : ℝ) = u₁ t := by
    rw [hx₁]
    field_simp
  have hxdiv₂ : x₂ / (t : ℝ) = u₂ t := by
    rw [hx₂]
    field_simp
  dsimp [x₁, x₂] at *
  simp only [ktPrediction, ktPotential]
  rw [Nat.cast_sub ht]
  simp only [Nat.cast_one]
  have hcast : (t : ℝ) - 1 + 1 = (t : ℝ) := by ring
  rw [hcast]
  rw [← hp₁, ← hp₂, ← hm₁, ← hm₂]
  rw [hxdiv₁, hxdiv₂]
  have hpow2 : (0 : ℝ) < 2 ^ (t - 1) := pow_pos (by norm_num) _
  field_simp [hε.ne', hΓp₁.ne', hΓp₂.ne', hΓm₁.ne', hΓm₂.ne',
    hΓt.ne', hpowP.ne', hpowM.ne', Real.pi_ne_zero, htpos.ne']
  ring

/-- The independent high ray has the claimed exponential-over-polynomial
growth.

Paper: `eq:kt-growth`.
-/
theorem independent_high_log_growth
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℕ =>
      Real.log (independentHighPrediction ε t) -
        ((t : ℝ) * ktRate (17 / 18 : ℝ) -
          (1 / 2) * Real.log (t : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  let b : ℕ → ℝ := fun _ => -(17 / 18 : ℝ)
  have hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C :=
    ⟨1, Filter.Eventually.of_forall (by norm_num [b])⟩
  have h := ktPrediction_log_ray_growth (s := (17 / 18 : ℝ))
    hε (by norm_num) b hb
  apply h.congr'
  · filter_upwards [eventually_ge_atTop 1] with t ht
    unfold independentHighPrediction independentHighState
    dsimp [b]
    rw [Nat.cast_sub ht]
    congr 3
    ring
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- The independent low ray has its corresponding KT rate expansion.

Paper: `eq:kt-growth`.
-/
theorem independent_low_log_growth
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℕ =>
      Real.log (independentLowPrediction ε t) -
        ((t : ℝ) * ktRate (1 / 18 : ℝ) -
          (1 / 2) * Real.log (t : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  let b : ℕ → ℝ := fun _ => -(1 / 18 : ℝ)
  have hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C :=
    ⟨1, Filter.Eventually.of_forall (by norm_num [b])⟩
  have h := ktPrediction_log_ray_growth (s := (1 / 18 : ℝ))
    hε (by norm_num) b hb
  apply h.congr'
  · filter_upwards [eventually_ge_atTop 1] with t ht
    unfold independentLowPrediction independentLowState
    dsimp [b]
    rw [Nat.cast_sub ht]
    congr 3
    ring
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- The high independent ray has a strictly larger exponential rate.
-/
theorem independent_ktRate_gap_pos :
    0 < ktRate (17 / 18 : ℝ) - ktRate (1 / 18 : ℝ) := by
  apply sub_pos.mpr
  exact ktRate_strictMonoOn (by norm_num) (by norm_num) (by norm_num)

/-- After subtracting the positive linear rate gap, the log prediction ratio
has a bounded remainder.
-/
theorem independent_log_prediction_ratio_growth
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℕ =>
      Real.log
          (independentHighPrediction ε t /
            independentLowPrediction ε t) -
        (t : ℝ) *
          (ktRate (17 / 18 : ℝ) - ktRate (1 / 18 : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  have h := (independent_high_log_growth hε).sub
    (independent_low_log_growth hε)
  apply h.congr'
  · filter_upwards [eventually_ge_atTop 2] with t ht
    have hord := independent_prediction_order hε ht
    rw [Real.log_div (ne_of_gt (hord.1.trans hord.2))
      (ne_of_gt hord.1)]
    ring
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- The independent prediction ratio tends to positive infinity because the
high ray has a strictly larger KT rate.

Proof: apply the two ray-growth estimates with constant shifts
`-17/18` and `-1/18`.  Their log-ratio has positive linear coefficient by
`ktRate_strictMonoOn`, so exponentiation tends to `atTop`.
-/
theorem independent_prediction_ratio_tendsto_atTop
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun t : ℕ =>
        independentHighPrediction ε t / independentLowPrediction ε t)
      atTop atTop := by
  have hO := independent_log_prediction_ratio_growth hε
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hgap := independent_ktRate_gap_pos
  have hlin : Tendsto (fun t : ℕ => (t : ℝ) *
      (ktRate (17 / 18 : ℝ) - ktRate (1 / 18 : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hgap
  have hlog : Tendsto (fun t : ℕ => Real.log
      (independentHighPrediction ε t / independentLowPrediction ε t))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hlinB : ∀ᶠ t : ℕ in atTop, B + C ≤ (t : ℝ) *
        (ktRate (17 / 18 : ℝ) - ktRate (1 / 18 : ℝ)) := by
      rw [eventually_atTop]
      exact tendsto_atTop_atTop.mp hlin (B + C)
    apply eventually_atTop.1
    filter_upwards [hlinB, hC] with t htlin htC
    simp only [Real.norm_eq_abs, norm_one, mul_one] at htC
    have hlower := (abs_le.mp htC).1
    linarith
  have hexp := Real.tendsto_exp_atTop.comp hlog
  apply hexp.congr'
  filter_upwards [eventually_ge_atTop 2] with t ht
  have hord := independent_prediction_order hε ht
  simp [Function.comp_apply,
    Real.exp_log (div_pos (hord.1.trans hord.2) hord.1)]

private theorem sum_range_exponential_lower_bound
    (R : ℕ → ℝ) {ε rate c : ℝ}
    (hε : 0 < ε) (hrate : 0 < rate) (hc : 0 < c)
    (hR : ∀ᶠ t : ℕ in atTop,
      c * ε * Real.exp (rate * (t : ℝ)) / Real.sqrt (t : ℝ) ≤ R t) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        c' * ε * Real.exp (rate * (T : ℝ)) / Real.sqrt (T : ℝ) ≤
          ∑ k ∈ Finset.range T, R (k + 1) := by
  let f : ℕ → ℝ := fun t =>
    c * ε * Real.exp (rate * (t : ℝ)) / Real.sqrt (t : ℝ)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hR
  let N := max 1 N₁
  have hRN : ∀ t, N ≤ t → f t ≤ R t := by
    intro t ht
    exact hN₁ t (le_trans (le_max_right 1 N₁) ht)
  have hfpos : ∀ t, 1 ≤ t → 0 < f t := by
    intro t ht
    dsimp [f]
    have : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_of_lt ht
    positivity
  have hRnonneg : ∀ t, N ≤ t → 0 ≤ R t := by
    intro t ht
    exact (hfpos t (le_trans (show 1 ≤ N by exact le_max_left 1 N₁) ht)).le.trans
      (hRN t ht)
  have hfTop : Tendsto f atTop atTop := by
    have hbase : Tendsto
        (fun t : ℕ => Real.exp (rate * (t : ℝ)) / Real.sqrt (t : ℝ))
        atTop atTop := by
      apply ((tendsto_exp_mul_div_rpow_atTop (1 / 2 : ℝ) rate hrate).comp
        tendsto_natCast_atTop_atTop).congr'
      exact Filter.Eventually.of_forall fun _ => by
        simp only [Function.comp_apply, Real.sqrt_eq_rpow]
    have hfraw := hbase.const_mul_atTop (mul_pos hc hε)
    apply hfraw.congr'
    exact Filter.Eventually.of_forall fun t => by dsimp [f]; ring
  let pref : ℝ := ∑ k ∈ Finset.range N, R (k + 1)
  have hlarge : ∀ᶠ T : ℕ in atTop, 2 * |pref| ≤ f T := by
    rw [eventually_atTop]
    exact tendsto_atTop_atTop.mp hfTop (2 * |pref|)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hlarge
  let T₀ := max (N + 1) N₂
  refine ⟨c / 2, div_pos hc (by norm_num), T₀,
    le_trans (by omega : 1 ≤ N + 1) (le_max_left _ _), ?_⟩
  intro T hT
  have hTN : N + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTN' : N ≤ T - 1 := by omega
  have hpref : pref ≤ ∑ k ∈ Finset.range (T - 1), R (k + 1) := by
    dsimp [pref]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTN')
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    exact hRnonneg (k + 1) (by omega)
  have hflarge : 2 * |pref| ≤ f T :=
    hN₂ T (le_trans (le_max_right (N + 1) N₂) hT)
  have hRT := hRN T (by omega)
  rw [show T = (T - 1) + 1 by omega, Finset.sum_range_succ]
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ T)]
  change c / 2 * ε * Real.exp (rate * (T : ℝ)) /
      Real.sqrt (T : ℝ) ≤ _
  have hfhalf : c / 2 * ε * Real.exp (rate * (T : ℝ)) /
      Real.sqrt (T : ℝ) = f T / 2 := by
    dsimp [f]
    ring
  rw [hfhalf]
  have hprefLower : -|pref| ≤
      ∑ k ∈ Finset.range (T - 1), R (k + 1) :=
    (neg_abs_le pref).trans hpref
  nlinarith

private theorem average_diverges_of_exponential_lower_bound
    (A : ℕ → ℝ) {ε rate c : ℝ} {T₀ : ℕ}
    (hε : 0 < ε) (hrate : 0 < rate) (hc : 0 < c)
    (hT₀ : ∀ T : ℕ, T₀ ≤ T →
      c * ε * Real.exp (rate * (T : ℝ)) / Real.sqrt (T : ℝ) ≤ A T) :
    Tendsto (fun T : ℕ => A T / (T : ℝ)) atTop atTop := by
  have hbase' : Tendsto
      (fun T : ℕ => Real.exp (rate * (T : ℝ)) /
        (Real.sqrt (T : ℝ) * (T : ℝ))) atTop atTop := by
    apply ((tendsto_exp_mul_div_rpow_atTop (3 / 2 : ℝ) rate hrate).comp
      tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by exact_mod_cast Nat.zero_lt_of_lt hT
    change Real.exp (rate * (T : ℝ)) / Real.rpow (T : ℝ) (3 / 2 : ℝ) =
      Real.exp (rate * (T : ℝ)) / (Real.sqrt (T : ℝ) * (T : ℝ))
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hTpos.ne']
    norm_num
  have hscaled' : Tendsto
      (fun T : ℕ => c * ε * Real.exp (rate * (T : ℝ)) /
        (Real.sqrt (T : ℝ) * (T : ℝ))) atTop atTop := by
    apply (hbase'.const_mul_atTop (mul_pos hc hε)).congr'
    exact Filter.Eventually.of_forall fun _ => by ring
  apply tendsto_atTop_mono' atTop _ hscaled'
  filter_upwards [eventually_ge_atTop (max 1 T₀)] with T hT
  have hTpos : (0 : ℝ) < T := by
    exact_mod_cast Nat.zero_lt_of_lt (le_trans (le_max_left 1 T₀) hT)
  have hbound := hT₀ T (le_trans (le_max_right 1 T₀) hT)
  calc
    c * ε * Real.exp (rate * (T : ℝ)) /
        (Real.sqrt (T : ℝ) * (T : ℝ)) =
        (c * ε * Real.exp (rate * (T : ℝ)) / Real.sqrt (T : ℝ)) /
          (T : ℝ) := by ring
    _ ≤ A T / (T : ℝ) := (div_le_div_iff_of_pos_right hTpos).2 hbound

/-- Independent network regret has an explicit exponential lower envelope.

Proof: eventually the prediction ratio is at least `74`, so the exact
round formula is at least `x_H/144`.  Apply `ktPrediction_ray_bounds` to the
high ray and retain the final summand of the cumulative regret, absorbing the
finite prefix into a later `T₀`.

Paper: `prop:independent-failure`.
-/
theorem independent_networkRegret_exponential_lower_bound
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        c * ε * Real.exp (ktRate (17 / 18 : ℝ) * (T : ℝ)) /
            Real.sqrt (T : ℝ) ≤ independentNetworkRegret ε T := by
  let b : ℕ → ℝ := fun _ => -(17 / 18 : ℝ)
  have hb : ∃ C : ℝ, ∀ᶠ t in atTop, |b t| ≤ C :=
    ⟨1, Filter.Eventually.of_forall (by norm_num [b])⟩
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    ktPrediction_ray_bounds (s := (17 / 18 : ℝ)) hε (by norm_num) b hb
  have hhigh : ∀ᶠ t : ℕ in atTop,
      c * ε * Real.exp ((t : ℝ) * ktRate (17 / 18 : ℝ)) /
          Real.sqrt (t : ℝ) ≤ independentHighPrediction ε t := by
    filter_upwards [hbounds, eventually_ge_atTop 1] with t htbound ht
    rw [show independentHighPrediction ε t =
        ktPrediction t ε ((17 / 18 : ℝ) * (t : ℝ) + b t) by
      unfold independentHighPrediction independentHighState
      dsimp [b]
      rw [Nat.cast_sub ht]
      congr 2
      ring]
    exact htbound.1
  have hratio : ∀ᶠ t : ℕ in atTop,
      (74 : ℝ) < independentHighPrediction ε t / independentLowPrediction ε t :=
    (independent_prediction_ratio_tendsto_atTop hε).eventually_gt_atTop 74
  have hround : ∀ᶠ t : ℕ in atTop,
      (c / 144) * ε *
          Real.exp (ktRate (17 / 18 : ℝ) * (t : ℝ)) /
          Real.sqrt (t : ℝ) ≤
        networkRoundRegret (independentLoss ε t) (independentPrediction ε t) 0 := by
    filter_upwards [hhigh, hratio, eventually_ge_atTop 2] with t hht hrat ht
    have hlow := (independent_prediction_order hε ht).1
    have hmul : 74 * independentLowPrediction ε t <
        independentHighPrediction ε t := (lt_div_iff₀ hlow).mp hrat
    rw [independent_networkRoundRegret_eq hε ht]
    have hscaled : (c / 144) * ε *
        Real.exp (ktRate (17 / 18 : ℝ) * (t : ℝ)) /
        Real.sqrt (t : ℝ) ≤ independentHighPrediction ε t / 144 := by
      convert div_le_div_of_nonneg_right hht (by norm_num : (0 : ℝ) ≤ 144) using 1
      ring_nf
    linarith
  have hsum := sum_range_exponential_lower_bound
    (fun t => networkRoundRegret (independentLoss ε t) (independentPrediction ε t) 0)
    hε (ktRate_pos (by norm_num : (17 / 18 : ℝ) ∈ Set.Ioo 0 1))
    (div_pos hc (by norm_num)) hround
  simpa [independentNetworkRegret] using hsum

/-- Final filter formulation of the independent-KT failure: average network
regret diverges to positive infinity.

Paper Proposition `prop:independent-failure`.
-/
theorem independent_networkRegret_diverges
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun T : ℕ => independentNetworkRegret ε T / (T : ℝ))
      atTop atTop := by
  obtain ⟨c, hc, T₀, hT₀, hbound⟩ :=
    independent_networkRegret_exponential_lower_bound hε
  exact average_diverges_of_exponential_lower_bound
    (independentNetworkRegret ε) hε
    (ktRate_pos (by norm_num : (17 / 18 : ℝ) ∈ Set.Ioo 0 1)) hc hbound

/-! ## State averaging with one gossip step -/

/-- A square matrix on the two counterexample nodes.
-/
abbrev CounterexampleMatrix :=
  Matrix CounterexampleNode CounterexampleNode ℝ

/-- The symmetric two-node stochastic matrix with disagreement eigenvalue
`ρ`: diagonal entries `(1+ρ)/2` and off-diagonal entries `(1-ρ)/2`.

Paper: `eq:counterexample-matrix`.
-/
def symmetricTwoNodeMatrix (ρ : ℝ) : CounterexampleMatrix :=
  fun i j => if i = j then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The matrix for one gossip step: diagonal `19/20`, off-diagonal `1/20`,
and disagreement eigenvalue `9/10`.

Paper: `eq:counterexample-matrix`.
-/
def counterexampleMixingMatrix : CounterexampleMatrix :=
  symmetricTwoNodeMatrix (9 / 10 : ℝ)

/-- The four entries of the fixed mixing matrix are exactly those displayed
in the manuscript.

Paper: `eq:counterexample-matrix`.
-/
theorem counterexampleMixingMatrix_entries :
    counterexampleMixingMatrix highNode highNode = 19 / 20 ∧
      counterexampleMixingMatrix highNode lowNode = 1 / 20 ∧
      counterexampleMixingMatrix lowNode highNode = 1 / 20 ∧
      counterexampleMixingMatrix lowNode lowNode = 19 / 20 := by
  norm_num [counterexampleMixingMatrix, symmetricTwoNodeMatrix, highNode,
    lowNode]

/-- Concrete matrix conditions used by the negative result: nonnegative
entries, symmetry, both stochasticity identities, and positive high-low
communication.

Paper: `app:gossip-failure`.
-/
def IsConnectedSymmetricDoublyStochastic
    (M : CounterexampleMatrix) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧
    M.transpose = M ∧
    (∀ i, ∑ j, M i j = 1) ∧
    (∀ j, ∑ i, M i j = 1) ∧
    0 < M highNode lowNode

/-- The displayed fixed matrix satisfies all structural matrix hypotheses.
-/
theorem counterexampleMixingMatrix_valid :
    IsConnectedSymmetricDoublyStochastic
      counterexampleMixingMatrix := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [counterexampleMixingMatrix, symmetricTwoNodeMatrix]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.transpose, counterexampleMixingMatrix,
        symmetricTwoNodeMatrix]
  · intro i
    fin_cases i <;>
      norm_num [Fin.sum_univ_two, counterexampleMixingMatrix,
        symmetricTwoNodeMatrix]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_two, counterexampleMixingMatrix,
        symmetricTwoNodeMatrix]
  · norm_num [counterexampleMixingMatrix, symmetricTwoNodeMatrix, highNode,
      lowNode]

/-- One state-averaging update `M (state - gradient)`.

Paper: `eq:gossip-baseline-recursion`.
-/
def mixingStep (M : CounterexampleMatrix)
    (state gradient : CounterexampleNode → ℝ) :
    CounterexampleNode → ℝ :=
  M *ᵥ (fun i => state i - gradient i)

/-- State recursion driven by one-based gradients: state `0` is zero and the
successor step consumes gradient `t+1`.

Paper: `eq:gossip-baseline-recursion`.
-/
def mixedState (M : CounterexampleMatrix)
    (gradient : ℕ → CounterexampleNode → ℝ) :
    ℕ → CounterexampleNode → ℝ
  | 0 => fun _ => 0
  | t + 1 => mixingStep M (mixedState M gradient t) (gradient (t + 1))

/-- KT predictions obtained from the recursive mixed state before one-based
round `t`.

Paper: `eq:gossip-baseline-recursion`.
-/
noncomputable def mixedPrediction (ε : ℝ) (M : CounterexampleMatrix)
    (gradient : ℕ → CounterexampleNode → ℝ) (t : ℕ) :
    CounterexampleNode → ℝ :=
  fun i => ktPrediction t ε (mixedState M gradient (t - 1) i)

/-- The fixed prescribed subgradient profile for the gossip counterexample.

Paper: `eq:counterexample-gradients`.
-/
def gossipGradient : ℕ → CounterexampleNode → ℝ :=
  fun _ => independentGradient

/-- The matrix mixes the mean exactly and multiplies disagreement by `9/10`.

Proof: enumerate the two coordinates, unfold matrix-vector
multiplication, and use `Finset.sum_fin_eq_sum_range`; both conclusions then
reduce to ring arithmetic.

Paper: `eq:mean-disagreement-recursion`.
-/
theorem counterexampleMixingStep_mean_disagreement
    (state gradient : CounterexampleNode → ℝ) :
    twoNodeMean (mixingStep counterexampleMixingMatrix state gradient) =
        twoNodeMean state - twoNodeMean gradient ∧
      twoNodeDisagreement
          (mixingStep counterexampleMixingMatrix state gradient) =
        (9 / 10 : ℝ) *
          (twoNodeDisagreement state - twoNodeDisagreement gradient) := by
  simp [twoNodeMean, twoNodeDisagreement, mixingStep, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, counterexampleMixingMatrix,
    symmetricTwoNodeMatrix, highNode, lowNode]
  constructor <;> ring

/-- The fixed gradient profile has mean `-1/2` and half-gap `-4/9`.
-/
theorem gossipGradient_mean_disagreement (t : ℕ) :
    twoNodeMean (gossipGradient t) = -(1 / 2 : ℝ) ∧
      twoNodeDisagreement (gossipGradient t) = -(4 / 9 : ℝ) := by
  norm_num [twoNodeMean, twoNodeDisagreement, gossipGradient, independentGradient,
    twoNodeProfile, highNode, lowNode]

/-- Direct recurrence for the mean and disagreement of the mixed state.

Paper: `eq:mean-disagreement-recursion`.
-/
theorem gossipState_mean_disagreement_recurrence (t : ℕ) :
    twoNodeMean
        (mixedState counterexampleMixingMatrix gossipGradient (t + 1)) =
      twoNodeMean (mixedState counterexampleMixingMatrix gossipGradient t) +
        1 / 2 ∧
    twoNodeDisagreement
        (mixedState counterexampleMixingMatrix gossipGradient (t + 1)) =
      (9 / 10 : ℝ) *
        (twoNodeDisagreement
          (mixedState counterexampleMixingMatrix gossipGradient t) + 4 / 9) := by
  rw [mixedState]
  have h := counterexampleMixingStep_mean_disagreement
    (mixedState counterexampleMixingMatrix gossipGradient t)
    (gossipGradient (t + 1))
  rw [(gossipGradient_mean_disagreement (t + 1)).1,
    (gossipGradient_mean_disagreement (t + 1)).2] at h
  norm_num at h ⊢
  exact h

/-- Closed-form mean after `t` state updates.

Paper: `eq:gossip-exact-state`.
-/
def gossipMeanState (t : ℕ) : ℝ :=
  (t : ℝ) / 2

/-- Closed-form half-disagreement after `t` state updates.

Paper: `eq:gossip-exact-state`.
-/
def gossipDisagreementState (t : ℕ) : ℝ :=
  4 * (1 - (9 / 10 : ℝ) ^ t)

/-- Closed-form state profile after `t` averaging updates.

Paper: `eq:gossip-exact-state`.
-/
def gossipClosedState (t : ℕ) : CounterexampleNode → ℝ :=
  twoNodeProfile
    (gossipMeanState t + gossipDisagreementState t)
    (gossipMeanState t - gossipDisagreementState t)

/-- High state immediately before one-based round `t`.

Paper: `eq:gossip-high-state`.
-/
def gossipHighState (t : ℕ) : ℝ :=
  gossipMeanState (t - 1) + gossipDisagreementState (t - 1)

/-- Low state immediately before one-based round `t`.

Paper: `eq:gossip-low-state`.
-/
def gossipLowState (t : ℕ) : ℝ :=
  gossipMeanState (t - 1) - gossipDisagreementState (t - 1)

/-- The recursively mixed state has the displayed exact closed form.

Proof: induct on `t`, use
`counterexampleMixingStep_mean_disagreement`, solve the scalar affine
recurrences, and recover the two coordinates from mean and disagreement.

Paper: `eq:gossip-exact-state`.
-/
theorem gossip_mixedState_eq_closedState (t : ℕ) :
    mixedState counterexampleMixingMatrix gossipGradient t =
      gossipClosedState t := by
  induction t with
  | zero =>
      funext i
      fin_cases i <;>
        norm_num [mixedState, gossipClosedState, gossipMeanState,
          gossipDisagreementState, twoNodeProfile, highNode]
  | succ t ih =>
      rw [mixedState, ih]
      funext i
      fin_cases i <;>
        simp [mixingStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          counterexampleMixingMatrix, symmetricTwoNodeMatrix, gossipClosedState,
          gossipMeanState, gossipDisagreementState, gossipGradient, independentGradient,
          twoNodeProfile, highNode, pow_succ] <;>
        ring

/-- Exact high-minus-low state gap before round `t`.
-/
theorem gossip_state_gap
    {t : ℕ} (_ht : 1 ≤ t) :
    gossipHighState t - gossipLowState t =
      8 * (1 - (9 / 10 : ℝ) ^ (t - 1)) := by
  simp [gossipHighState, gossipLowState, gossipDisagreementState]
  ring

/-- The state gap remains strictly below eight at every finite round.
-/
theorem gossip_state_gap_lt_eight
    {t : ℕ} (ht : 1 ≤ t) :
    gossipHighState t - gossipLowState t < 8 := by
  rw [gossip_state_gap ht]
  have hp : 0 < (9 / 10 : ℝ) ^ (t - 1) := by positivity
  nlinarith

/-- Both closed-form gossip states lie in the legal round-`t` KT prediction
domain.

Proof: either use stochasticity of the recursion and the unit gradient
bound, or verify the two displayed formulas directly.  The former follows by
induction because every new coordinate is a convex combination of values in
`[-t,t]`.
-/
theorem gossip_states_mem_predictionDomain
    {t : ℕ} (ht : 1 ≤ t) :
    gossipHighState t ∈ ktPredictionDomain t ∧
      gossipLowState t ∈ ktPredictionDomain t := by
  have hbern := one_add_mul_le_pow
    (a := -(1 / 10 : ℝ)) (by norm_num) (t - 1)
  have hpow : (9 / 10 : ℝ) ^ (t - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hn : 0 ≤ ((t - 1 : ℕ) : ℝ) := by positivity
  simp only [ktPredictionDomain, Set.mem_ofPred_eq, gossipHighState,
    gossipLowState, gossipMeanState, gossipDisagreementState]
  rw [show (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub ht, Nat.cast_one], abs_le, abs_le]
  norm_num at hbern
  constructor <;> constructor <;> nlinarith

/-- High prediction from the closed-form state.
-/
noncomputable def gossipHighPrediction (ε : ℝ) (t : ℕ) : ℝ :=
  ktPrediction t ε (gossipHighState t)

/-- Low prediction from the closed-form state.
-/
noncomputable def gossipLowPrediction (ε : ℝ) (t : ℕ) : ℝ :=
  ktPrediction t ε (gossipLowState t)

/-- Closed-form two-node gossip prediction profile.
-/
noncomputable def gossipPrediction
    (ε : ℝ) (t : ℕ) : CounterexampleNode → ℝ :=
  twoNodeProfile (gossipHighPrediction ε t) (gossipLowPrediction ε t)

/-- The recursive mixed predictions equal the precomputed closed-form
predictions.
-/
theorem gossip_mixedPrediction_eq
    (ε : ℝ) {t : ℕ} (_ht : 1 ≤ t) :
    mixedPrediction ε counterexampleMixingMatrix gossipGradient t =
      gossipPrediction ε t := by
  funext i
  unfold mixedPrediction gossipPrediction gossipHighPrediction
    gossipLowPrediction gossipHighState gossipLowState
  rw [gossip_mixedState_eq_closedState (t - 1)]
  fin_cases i <;>
    simp [gossipClosedState, twoNodeProfile, highNode]

/-- From round two onward both predictions are positive and the low one is
strictly smaller.
-/
theorem gossip_prediction_order
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    0 < gossipLowPrediction ε t ∧
      gossipLowPrediction ε t < gossipHighPrediction ε t := by
  have ht1 : 1 ≤ t := by omega
  let n := t - 1
  have hnNat : 0 < n := by
    dsimp [n]
    omega
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hbern := one_add_mul_le_pow (a := -(1 / 10 : ℝ)) (by norm_num) n
  norm_num at hbern
  have hpowlt : (9 / 10 : ℝ) ^ n < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hnNat.ne'
  have hlowpos : 0 < gossipLowState t := by
    simp only [gossipLowState, gossipMeanState, gossipDisagreementState]
    change 0 < (n : ℝ) / 2 - 4 * (1 - (9 / 10 : ℝ) ^ n)
    nlinarith
  have hhighpos : 0 < gossipHighState t := by
    simp only [gossipHighState, gossipMeanState, gossipDisagreementState]
    change 0 < (n : ℝ) / 2 + 4 * (1 - (9 / 10 : ℝ) ^ n)
    nlinarith
  have hlow_high : gossipLowState t < gossipHighState t := by
    rw [← sub_pos, gossip_state_gap ht1]
    dsimp [n] at hpowlt ⊢
    nlinarith
  rcases gossip_states_mem_predictionDomain ht1 with ⟨hH, hL⟩
  have hlow_mem := nonnegative_mem_Icc_of_mem_ktPredictionDomain hlowpos.le hL
  have hhigh_mem := nonnegative_mem_Icc_of_mem_ktPredictionDomain hhighpos.le hH
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 ((t : ℝ) - 1) :=
    ⟨le_rfl, sub_nonneg.mpr (by exact_mod_cast ht1)⟩
  have hmono := ktPrediction_strictMonoOn_nonnegative ht1 hε
  exact ⟨by
    simpa [gossipLowPrediction, ktPrediction] using
      hmono hzero_mem hlow_mem hlowpos,
    hmono hlow_mem hhigh_mem hlow_high⟩

/-- The high-node affine loss for the state-averaging construction.

Paper: `eq:counterexample-high-loss`.
-/
def gossipHighLoss : ℝ → ℝ :=
  independentHighLoss

/-- The precomputed low-node loss.  Round one is affine as in the manuscript;
later rounds place the kink at the closed-form low prediction.

Paper: `eq:kink-loss`.
-/
noncomputable def gossipLowLoss (ε : ℝ) (t : ℕ) : ℝ → ℝ :=
  twoNodeKinkLowLoss t (gossipLowPrediction ε t)

/-- The precomputed loss sequence for the construction with one gossip step.
-/
noncomputable def gossipLoss
    (ε : ℝ) (t : ℕ) : CounterexampleNode → ℝ → ℝ :=
  fun i => if i = highNode then gossipHighLoss else gossipLowLoss ε t

/-- Every precomputed gossip loss is convex with globally unit-bounded
subgradients.
-/
theorem gossip_losses_uniformlyBounded
    (ε : ℝ) (t : ℕ) (i : CounterexampleNode) :
    UniformlyBoundedSubgradients 1 (gossipLoss ε t i) := by
  fin_cases i
  · simpa [gossipLoss, gossipHighLoss, independentHighLoss, highNode] using
      affineLoss_uniformlyBoundedSubgradients
        (slope := -(17 / 18 : ℝ)) (G := 1) (by norm_num)
  · simpa [gossipLoss, gossipLowLoss, highNode] using
      twoNodeKinkLowLoss_uniformlyBounded t (gossipLowPrediction ε t)

/-- The prescribed gradients are valid subgradients at the closed-form
predictions, hence also at the predictions produced by the recursion.
-/
theorem gossip_gradient_isSubgradient
    (ε : ℝ) {t : ℕ} (_ht : 1 ≤ t) (i : CounterexampleNode) :
    IsSubgradientAt (gossipLoss ε t i) (gossipGradient t i)
      (gossipPrediction ε t i) := by
  fin_cases i
  · intro y
    simp [gossipLoss, gossipGradient, independentGradient, gossipPrediction,
      gossipHighLoss, independentHighLoss, affineLoss, twoNodeProfile, highNode]
    ring_nf
    exact le_rfl
  · simpa [gossipLoss, gossipGradient, independentGradient, gossipPrediction,
      gossipLowLoss, twoNodeProfile, highNode] using
      twoNodeKinkLowLoss_subgradient t (gossipLowPrediction ε t)

/-- The same oracle validity statement at the predictions generated by the
actual recursion with one gossip step.

Proof: rewrite the recursive prediction with
`gossip_mixedPrediction_eq` and apply `gossip_gradient_isSubgradient`.
-/
theorem gossip_gradient_isSubgradient_mixed
    {ε : ℝ} (_hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    (i : CounterexampleNode) :
    IsSubgradientAt (gossipLoss ε t i) (gossipGradient t i)
      (mixedPrediction ε counterexampleMixingMatrix gossipGradient t i) := by
  rw [gossip_mixedPrediction_eq ε ht]
  exact gossip_gradient_isSubgradient ε ht i

/-- Both gossip losses vanish at comparator zero.
-/
theorem gossip_loss_zero
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t)
    (i : CounterexampleNode) :
    gossipLoss ε t i 0 = 0 := by
  by_cases hi : i = highNode
  · simp [gossipLoss, hi, gossipHighLoss, independentHighLoss, affineLoss]
  · simp only [gossipLoss, ite_eq_right hi]
    simp only [gossipLowLoss, twoNodeKinkLowLoss]
    by_cases ht1 : t = 1
    · rw [ite_eq_left ht1]
      simp [affineLoss]
    · rw [ite_eq_right ht1]
      simp only [kinkLoss]
      have hp := (gossip_prediction_order (t := t) hε (by omega)).1.le
      rw [ite_eq_left hp]
      ring

/-- Exact cross-evaluated network regret on every tail round.

Proof: enumerate the four prediction/loss pairs.  Prediction ordering
puts the high prediction on the right branch of the low loss and the low
prediction at its kink.  The resulting coefficients simplify to `1/72` and
`-37/72`.

Paper: `eq:kink-one-round-regret`.
-/
theorem gossip_networkRoundRegret_eq
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    networkRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0 =
      (gossipHighPrediction ε t -
        37 * gossipLowPrediction ε t) / 72 := by
  have hord := gossip_prediction_order hε ht
  have hzero := hord.1.le
  have hnot : ¬ gossipHighPrediction ε t ≤ gossipLowPrediction ε t :=
    not_le.mpr hord.2
  have ht1 : t ≠ 1 := by omega
  simp [networkRoundRegret, nodeCount, Fin.sum_univ_two,
    gossipLoss, gossipPrediction, gossipHighLoss, gossipLowLoss,
    independentHighLoss, twoNodeKinkLowLoss, affineLoss, kinkLoss,
    twoNodeProfile, highNode, hzero, hnot, ht1]
  ring

/-- The first gossip round has zero network regret because both predictions
are zero and both first-round losses are affine through the origin.
-/
theorem gossip_networkRoundRegret_one
    {ε : ℝ} (_hε : 0 < ε) :
    networkRoundRegret (gossipLoss ε 1) (gossipPrediction ε 1) 0 = 0 := by
  norm_num [networkRoundRegret, nodeCount, Fin.sum_univ_two,
    gossipLoss, gossipPrediction, gossipHighLoss, gossipLowLoss,
    gossipHighPrediction, gossipLowPrediction, gossipHighState, gossipLowState,
    gossipMeanState, gossipDisagreementState, ktPrediction, affineLoss,
    independentHighLoss, twoNodeKinkLowLoss, twoNodeProfile, highNode]

/-- Exact average local regret on every tail round.

Supplementary local-regret identity for the gossip construction.
-/
theorem gossip_localRoundRegret_eq
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    localRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0 =
      -(17 * gossipHighPrediction ε t + gossipLowPrediction ε t) / 36 := by
  have hord := gossip_prediction_order hε ht
  have hzero := hord.1.le
  have ht1 : t ≠ 1 := by omega
  simp [localRoundRegret, average, nodeCount, Fin.sum_univ_two,
    gossipLoss, gossipPrediction, gossipHighLoss, gossipLowLoss,
    independentHighLoss, twoNodeKinkLowLoss, affineLoss, kinkLoss,
    twoNodeProfile, highNode, hzero, ht1]
  ring

/-- The exact local regret is strictly negative from round two onward.
-/
theorem gossip_localRoundRegret_neg
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 2 ≤ t) :
    localRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0 < 0 := by
  rw [gossip_localRoundRegret_eq hε ht]
  have hord := gossip_prediction_order hε ht
  nlinarith

/-- Cumulative network regret with one gossip step over rounds `1, ..., T`.

Paper Theorem `thm:one-gossip-step-counterexample`.
-/
noncomputable def gossipNetworkRegret (ε : ℝ) (T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T,
    networkRoundRegret (gossipLoss ε (k + 1))
      (gossipPrediction ε (k + 1)) 0

/-- The range sum for one gossip step is exactly `Core.networkRegret` on `Fin T`.

Proof: unfold `gossipNetworkRegret` and `networkRegret`, rewrite the
sum over `Fin T` with `Fin.sum_univ_eq_sum_range`, and close by reflexivity.

Paper: `thm:one-gossip-step-counterexample`.
-/
theorem gossipNetworkRegret_eq_networkRegret
    (ε : ℝ) (T : ℕ) :
    gossipNetworkRegret ε T =
      networkRegret
        (fun t : Fin T => gossipLoss ε (t.val + 1))
        (fun t : Fin T => gossipPrediction ε (t.val + 1)) 0 := by
  unfold gossipNetworkRegret networkRegret
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun k => networkRoundRegret (gossipLoss ε (k + 1))
      (gossipPrediction ε (k + 1)) 0) T

private def gossipLowShift (t : ℕ) : ℝ :=
  -(9 / 2 : ℝ) + 4 * (9 / 10 : ℝ) ^ (t - 1)

private lemma gossipLowShift_bounded :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, |gossipLowShift t| ≤ C := by
  refine ⟨9 / 2, Filter.Eventually.of_forall ?_⟩
  intro t
  have hp0 : 0 ≤ (9 / 10 : ℝ) ^ (t - 1) := by positivity
  have hp1 : (9 / 10 : ℝ) ^ (t - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  rw [gossipLowShift, abs_of_nonpos (by nlinarith)]
  nlinarith

/-- The low gossip prediction lies on the `s=1/2` KT ray with bounded shift,
so its logarithm has the displayed asymptotic expansion.

Paper: `eq:gossip-low-growth`.
-/
theorem gossip_low_log_growth
    {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℕ =>
      Real.log (gossipLowPrediction ε t) -
        ((t : ℝ) * ktRate (1 / 2 : ℝ) -
          (1 / 2) * Real.log (t : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  have h := ktPrediction_log_ray_growth (s := (1 / 2 : ℝ))
    hε (by norm_num) gossipLowShift gossipLowShift_bounded
  apply h.congr'
  · filter_upwards [eventually_ge_atTop 1] with t ht
    unfold gossipLowPrediction gossipLowState gossipMeanState
      gossipDisagreementState
    dsimp [gossipLowShift]
    rw [Nat.cast_sub ht]
    congr 3
    ring
  · exact Filter.Eventually.of_forall fun _ => rfl

/-- The fixed limiting state gap of eight produces prediction ratio `81`.

Proof: rewrite the states as the `s=1/2` ray with limiting shifts
`7/2` and `-9/2`, apply `ktPrediction_shift_ratio_tendsto`, then evaluate
`exp (8 * artanh (1/2))`.

Paper: `eq:gossip-ratio-limit`.
-/
theorem gossip_prediction_ratio_tendsto
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun t : ℕ => gossipHighPrediction ε t / gossipLowPrediction ε t)
      atTop (𝓝 81) := by
  let e₁ : ℕ → ℝ := fun t => -4 * (9 / 10 : ℝ) ^ (t - 1)
  let e₂ : ℕ → ℝ := fun t => 4 * (9 / 10 : ℝ) ^ (t - 1)
  have hpbase : Tendsto (fun t : ℕ => (9 / 10 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpshift : Tendsto (fun t : ℕ => (9 / 10 : ℝ) ^ (t - 1))
      atTop (𝓝 0) := by
    have hdiv := hpbase.div_const (9 / 10 : ℝ)
    norm_num at hdiv
    apply hdiv.congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [show t = (t - 1) + 1 by omega, pow_succ]
    norm_num
  have he₁ : Tendsto e₁ atTop (𝓝 0) := by
    simpa [e₁] using hpshift.const_mul (-4)
  have he₂ : Tendsto e₂ atTop (𝓝 0) := by
    simpa [e₂] using hpshift.const_mul 4
  have h := ktPrediction_shift_ratio_tendsto
    (s := (1 / 2 : ℝ)) (b₁ := (7 / 2 : ℝ)) (b₂ := -(9 / 2 : ℝ))
    hε (by norm_num) e₁ e₂ he₁ he₂
  have hlimit : Real.exp (((7 / 2 : ℝ) - -(9 / 2 : ℝ)) *
      Real.artanh (1 / 2 : ℝ)) = 81 := by
    rw [Real.artanh_eq_half_log
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1)]
    norm_num [div_eq_mul_inv]
    have hexponent : 8 * (1 / 2 * Real.log 3) = Real.log 81 := by
      rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]
      ring
    rw [hexponent, Real.exp_log (by norm_num)]
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hhigh : gossipHighState t =
      (1 / 2 : ℝ) * (t : ℝ) + 7 / 2 + e₁ t := by
    unfold gossipHighState gossipMeanState gossipDisagreementState
    dsimp [e₁]
    rw [Nat.cast_sub ht]
    ring
  have hlow : gossipLowState t =
      (1 / 2 : ℝ) * (t : ℝ) + -(9 / 2) + e₂ t := by
    unfold gossipLowState gossipMeanState gossipDisagreementState
    dsimp [e₂]
    rw [Nat.cast_sub ht]
    ring
  unfold gossipHighPrediction gossipLowPrediction
  rw [hhigh, hlow]

/-- Eventually the exact round regret is at least one quarter of the low
prediction.
-/
theorem gossip_roundRegret_eventually_lower
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      gossipLowPrediction ε t / 4 ≤
        networkRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0 := by
  have hratio : ∀ᶠ t : ℕ in atTop,
      (55 : ℝ) < gossipHighPrediction ε t / gossipLowPrediction ε t :=
    (gossip_prediction_ratio_tendsto hε).eventually_const_lt (by norm_num)
  filter_upwards [hratio, eventually_ge_atTop 2] with t hrat ht
  rw [gossip_networkRoundRegret_eq hε ht]
  have hlow := (gossip_prediction_order hε ht).1
  have hmul : 55 * gossipLowPrediction ε t < gossipHighPrediction ε t :=
    (lt_div_iff₀ hlow).mp hrat
  nlinarith

/-- Exponential lower bound for network regret with one gossip step.
The threshold is explicitly at least one, so every square root and horizon
normalization is on the manuscript's intended domain.

Proof: combine `gossip_roundRegret_eventually_lower` with the lower
half of `ktPrediction_ray_bounds` at `s=1/2`.  Keep the final positive tail
term and absorb the finite prefix by increasing `T₀` and decreasing `c`.

Paper: `eq:gossip-exponential-lower-bound`.
-/
theorem gossip_networkRegret_exponential_lower_bound
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        c * ε * Real.exp (ktRate (1 / 2 : ℝ) * (T : ℝ)) /
            Real.sqrt (T : ℝ) ≤ gossipNetworkRegret ε T := by
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    ktPrediction_ray_bounds (s := (1 / 2 : ℝ)) hε (by norm_num)
      gossipLowShift gossipLowShift_bounded
  have hlow : ∀ᶠ t : ℕ in atTop,
      c * ε * Real.exp ((t : ℝ) * ktRate (1 / 2 : ℝ)) /
          Real.sqrt (t : ℝ) ≤ gossipLowPrediction ε t := by
    filter_upwards [hbounds, eventually_ge_atTop 1] with t htbound ht
    rw [show gossipLowPrediction ε t =
        ktPrediction t ε ((1 / 2 : ℝ) * (t : ℝ) + gossipLowShift t) by
      unfold gossipLowPrediction gossipLowState gossipMeanState gossipDisagreementState
      dsimp [gossipLowShift]
      rw [Nat.cast_sub ht]
      congr 2
      ring]
    exact htbound.1
  have hround : ∀ᶠ t : ℕ in atTop,
      (c / 4) * ε * Real.exp (ktRate (1 / 2 : ℝ) * (t : ℝ)) /
          Real.sqrt (t : ℝ) ≤
        networkRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0 := by
    filter_upwards [hlow, gossip_roundRegret_eventually_lower hε] with t hlt hrt
    have hscaled : (c / 4) * ε *
        Real.exp (ktRate (1 / 2 : ℝ) * (t : ℝ)) /
        Real.sqrt (t : ℝ) ≤ gossipLowPrediction ε t / 4 := by
      convert div_le_div_of_nonneg_right hlt (by norm_num : (0 : ℝ) ≤ 4) using 1
      ring_nf
    exact hscaled.trans hrt
  have hsum := sum_range_exponential_lower_bound
    (fun t => networkRoundRegret (gossipLoss ε t) (gossipPrediction ε t) 0)
    hε (ktRate_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1))
    (div_pos hc (by norm_num)) hround
  simpa [gossipNetworkRegret] using hsum

/-- One gossip step still has divergent average network regret.

Paper Theorem `thm:one-gossip-step-counterexample`.
-/
theorem gossip_networkRegret_diverges
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ => gossipNetworkRegret ε T / (T : ℝ))
      atTop atTop := by
  obtain ⟨c, hc, T₀, hT₀, hbound⟩ :=
    gossip_networkRegret_exponential_lower_bound hε
  exact average_diverges_of_exponential_lower_bound
    (gossipNetworkRegret ε) hε
    (ktRate_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)) hc hbound

/-- Bundled construction with one gossip step: its precomputed losses are
valid, it has the displayed exponential lower bound, and its horizon average
diverges.

Paper Theorem `thm:one-gossip-step-counterexample`.
-/
theorem one_gossip_step_counterexample
    {ε : ℝ} (hε : 0 < ε) :
    (∀ t : ℕ, 1 ≤ t → ∀ i : CounterexampleNode,
      UniformlyBoundedSubgradients 1 (gossipLoss ε t i) ∧
        IsSubgradientAt (gossipLoss ε t i) (gossipGradient t i)
          (mixedPrediction ε counterexampleMixingMatrix gossipGradient t i)) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
        ∀ T : ℕ, T₀ ≤ T →
          c * ε * Real.exp (ktRate (1 / 2 : ℝ) * (T : ℝ)) /
              Real.sqrt (T : ℝ) ≤ gossipNetworkRegret ε T) ∧
      Tendsto (fun T : ℕ => gossipNetworkRegret ε T / (T : ℝ))
        atTop atTop := by
  refine ⟨?_, gossip_networkRegret_exponential_lower_bound hε,
    gossip_networkRegret_diverges hε⟩
  intro t ht i
  exact ⟨gossip_losses_uniformlyBounded ε t i,
    gossip_gradient_isSubgradient_mixed hε ht i⟩

/-! ## Any preassigned finite number of gossip steps -/

/-- The desired disagreement eigenvalue raised to the reciprocal
of a positive number of gossip steps.
-/
noncomputable def gossipStepDisagreementEigenvalue (s : ℕ) : ℝ :=
  Real.rpow (9 / 10 : ℝ) (1 / (s : ℝ))

/-- The explicit matrix for a preassigned number `s` of gossip steps.

Its off-diagonal entry is `(1 - η_s)/2`.
Paper Appendix `app:gossip-failure`.
-/
noncomputable def gossipStepMixingMatrix (s : ℕ) : CounterexampleMatrix :=
  symmetricTwoNodeMatrix (gossipStepDisagreementEigenvalue s)

private lemma symmetricTwoNodeMatrix_mul (ρ σ : ℝ) :
    symmetricTwoNodeMatrix ρ * symmetricTwoNodeMatrix σ =
      symmetricTwoNodeMatrix (ρ * σ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmetricTwoNodeMatrix] <;>
    ring

private lemma symmetricTwoNodeMatrix_pow (ρ : ℝ) (n : ℕ) :
    symmetricTwoNodeMatrix ρ ^ n = symmetricTwoNodeMatrix (ρ ^ n) := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [symmetricTwoNodeMatrix]
  | succ n ih =>
      rw [pow_succ, ih, symmetricTwoNodeMatrix_mul, pow_succ]

/-- The explicit gossip matrix is connected, symmetric, and doubly stochastic
for every positive number of gossip steps.
-/
theorem gossipStepMixingMatrix_valid
    {s : ℕ} (hs : 1 ≤ s) :
    IsConnectedSymmetricDoublyStochastic (gossipStepMixingMatrix s) := by
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hexppos : 0 < 1 / (s : ℝ) := one_div_pos.mpr hspos
  have hηpos : 0 < gossipStepDisagreementEigenvalue s := by
    unfold gossipStepDisagreementEigenvalue
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hηlt : gossipStepDisagreementEigenvalue s < 1 := by
    unfold gossipStepDisagreementEigenvalue
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hexppos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [gossipStepMixingMatrix, symmetricTwoNodeMatrix] <;> linarith
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose, gossipStepMixingMatrix, symmetricTwoNodeMatrix]
  · intro i
    fin_cases i <;>
      simp [Fin.sum_univ_two, gossipStepMixingMatrix, symmetricTwoNodeMatrix] <;>
      ring
  · intro j
    fin_cases j <;>
      simp [Fin.sum_univ_two, gossipStepMixingMatrix, symmetricTwoNodeMatrix] <;>
      ring
  · simp [gossipStepMixingMatrix, symmetricTwoNodeMatrix, highNode, lowNode]
    linarith

/-- After exactly `s` gossip steps, the explicit matrix has the fixed effective
mixing operator used in the counterexample with one gossip step.

Proof: diagonalize `symmetricTwoNodeMatrix` into consensus and
disagreement projectors.  Matrix powers preserve the consensus eigenvalue and
raise the disagreement eigenvalue to `s`; `Real.rpow_nat_inv_pow_nat` reduces
the latter to `9/10` under `1 ≤ s`.
-/
theorem gossipStepMixingMatrix_pow
    {s : ℕ} (hs : 1 ≤ s) :
    gossipStepMixingMatrix s ^ s = counterexampleMixingMatrix := by
  rw [gossipStepMixingMatrix, symmetricTwoNodeMatrix_pow,
    counterexampleMixingMatrix]
  congr 1
  unfold gossipStepDisagreementEigenvalue
  have hs0 : s ≠ 0 := by omega
  rw [show 1 / (s : ℝ) = (s : ℝ)⁻¹ by ring]
  exact Real.rpow_inv_natCast_pow (by norm_num) hs0

/-- Predictions for `s` gossip steps per online round, using `M^s` as the
effective mixing operator.
-/
noncomputable def multiStepPrediction
    (ε : ℝ) (M : CounterexampleMatrix) (s t : ℕ) :
    CounterexampleNode → ℝ :=
  mixedPrediction ε (M ^ s) gossipGradient t

/-- Cumulative regret with `s` gossip steps against the same precomputed
loss sequence.  The loss definition remains independent of the recursive state.

Paper Appendix `app:gossip-failure`, fixed-number-of-steps construction.
-/
noncomputable def multiStepNetworkRegret
    (ε : ℝ) (M : CounterexampleMatrix) (s T : ℕ) : ℝ :=
  ∑ k ∈ Finset.range T,
    networkRoundRegret (gossipLoss ε (k + 1))
      (multiStepPrediction ε M s (k + 1)) 0

/-- The range sum with `s` gossip steps equals `Core.networkRegret` on `Fin T`,
with the same precomputed losses and predictions.

Proof: unfold `multiStepNetworkRegret` and `networkRegret`, rewrite the
sum over `Fin T` with `Fin.sum_univ_eq_sum_range`, and simplify the coerced
finite index in each summand.

Paper: `app:gossip-failure`.
-/
theorem multiStepNetworkRegret_eq_networkRegret
    (ε : ℝ) (M : CounterexampleMatrix) (s T : ℕ) :
    multiStepNetworkRegret ε M s T =
      networkRegret
        (fun t : Fin T => gossipLoss ε (t.val + 1))
        (fun t : Fin T => multiStepPrediction ε M s (t.val + 1)) 0 := by
  unfold multiStepNetworkRegret networkRegret
  symm
  exact Fin.sum_univ_eq_sum_range
    (fun k => networkRoundRegret (gossipLoss ε (k + 1))
      (multiStepPrediction ε M s (k + 1)) 0) T

/-- For the explicit matrix, the predictions after `s` gossip steps agree with
the closed-form trajectory with one gossip step.
-/
theorem gossipStepMixingMatrix_prediction_eq
    {s : ℕ} (hs : 1 ≤ s) (ε : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    multiStepPrediction ε (gossipStepMixingMatrix s) s t =
      gossipPrediction ε t := by
  unfold multiStepPrediction
  rw [gossipStepMixingMatrix_pow hs]
  exact gossip_mixedPrediction_eq ε ht

/-- The same precomputed losses and gradients are valid for the explicit
recursion with `s` gossip steps.
-/
theorem gossipStepMixingMatrix_gradient_isSubgradient
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (_hε : 0 < ε)
    {t : ℕ} (ht : 1 ≤ t) (i : CounterexampleNode) :
    IsSubgradientAt (gossipLoss ε t i) (gossipGradient t i)
      (multiStepPrediction ε (gossipStepMixingMatrix s) s t i) := by
  rw [gossipStepMixingMatrix_prediction_eq hs ε ht]
  exact gossip_gradient_isSubgradient ε ht i

/-- The entire finite-horizon regret trace for `s` gossip steps equals the fixed
trace with one gossip step.
-/
theorem gossipStepMixingMatrix_networkRegret_eq
    {s : ℕ} (hs : 1 ≤ s) (ε : ℝ) (T : ℕ) :
    multiStepNetworkRegret ε (gossipStepMixingMatrix s) s T =
      gossipNetworkRegret ε T := by
  unfold multiStepNetworkRegret gossipNetworkRegret
  apply Finset.sum_congr rfl
  intro k hk
  rw [gossipStepMixingMatrix_prediction_eq hs ε (Nat.le_add_left 1 k)]

/-- Each explicit counterexample with `s` gossip steps inherits the same precise
exponential lower bound.

Paper Appendix `app:gossip-failure`, fixed-number-of-steps construction.
-/
theorem gossipStepMixingMatrix_exponential_lower_bound
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      ∀ T : ℕ, T₀ ≤ T →
        c * ε * Real.exp (ktRate (1 / 2 : ℝ) * (T : ℝ)) /
            Real.sqrt (T : ℝ) ≤
          multiStepNetworkRegret ε (gossipStepMixingMatrix s) s T := by
  obtain ⟨c, hc, T₀, hT₀, hbound⟩ :=
    gossip_networkRegret_exponential_lower_bound hε
  refine ⟨c, hc, T₀, hT₀, ?_⟩
  intro T hT
  rw [gossipStepMixingMatrix_networkRegret_eq hs ε T]
  exact hbound T hT

/-- For every preassigned positive number `s` of gossip steps, a connected
symmetric doubly stochastic matrix gives divergent average network regret
for every positive endowment.  The matrix may depend on `s` and is chosen
before `ε` and the horizon.

Proof: choose `gossipStepMixingMatrix s`, use
`gossipStepMixingMatrix_valid` and `gossipStepMixingMatrix_pow`, identify its regret
with `gossipNetworkRegret`, and apply `gossip_networkRegret_diverges`.

Paper Appendix `app:gossip-failure`, fixed-number-of-steps construction.
-/
theorem no_graphIndependent_finite_gossip_step_count :
    ∀ s : ℕ, 1 ≤ s →
      ∃ M : CounterexampleMatrix,
        IsConnectedSymmetricDoublyStochastic M ∧
          M ^ s = counterexampleMixingMatrix ∧
          ∀ ε : ℝ, 0 < ε →
            (∀ t : ℕ, 1 ≤ t → ∀ i : CounterexampleNode,
              UniformlyBoundedSubgradients 1 (gossipLoss ε t i) ∧
                IsSubgradientAt (gossipLoss ε t i) (gossipGradient t i)
                  (multiStepPrediction ε M s t i)) ∧
              (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧
                ∀ T : ℕ, T₀ ≤ T →
                  c * ε *
                      Real.exp (ktRate (1 / 2 : ℝ) * (T : ℝ)) /
                      Real.sqrt (T : ℝ) ≤
                    multiStepNetworkRegret ε M s T) ∧
              Tendsto
                (fun T : ℕ => multiStepNetworkRegret ε M s T / (T : ℝ))
                atTop atTop := by
  intro s hs
  refine ⟨gossipStepMixingMatrix s, gossipStepMixingMatrix_valid hs,
    gossipStepMixingMatrix_pow hs, ?_⟩
  intro ε hε
  refine ⟨?_, gossipStepMixingMatrix_exponential_lower_bound hs hε, ?_⟩
  · intro t ht i
    exact ⟨gossip_losses_uniformlyBounded ε t i,
      gossipStepMixingMatrix_gradient_isSubgradient hs hε ht i⟩
  · have hdiv := gossip_networkRegret_diverges hε
    apply hdiv.congr'
    exact Filter.Eventually.of_forall fun T => by
      change gossipNetworkRegret ε T / (T : ℝ) =
        multiStepNetworkRegret ε (gossipStepMixingMatrix s) s T / (T : ℝ)
      rw [gossipStepMixingMatrix_networkRegret_eq hs ε T]

end

end ComparatorAdaptiveNetworkRegret
