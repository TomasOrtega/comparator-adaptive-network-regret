import ComparatorAdaptiveNetworkRegret.Correction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open scoped BigOperators
open Filter

namespace ComparatorAdaptiveNetworkRegret

/-!
# Krichevsky--Trofimov coin betting

This module gives the statement surface for the scalar KT instance in
`paper/main.tex`, Section `sec:kt-analysis`. A Lean trace is zero-indexed:
feedback `t` is the paper's `z_{t+1}`, the state `ktState feedback t` is the
paper's `S_t`, and `ktAction η feedback t` is the paper's `a_{t+1}`.

The Gamma formula is never used implicitly outside its paper domain.  In
particular, `ktConjugate` is restricted to the closed reachable-state interval
`[-T,T]`, which is contained in the open domain of `F_T^KT`.
-/

/-- The open domain `|s| < t + 1` of the time-`t` KT potential.

Paper domain after equation `eq:kt-potential`.
-/
def ktPotentialDomain (t : ℕ) : Set ℝ :=
  {s | |s| < (t : ℝ) + 1}

/-- The closed interval `|s| ≤ t` containing every state reachable after
`t` unit-bounded feedbacks.

This supports paper equation `eq:nodewise-kt-regret`.
-/
def ktReachableStateDomain (t : ℕ) : Set ℝ :=
  {s | |s| ≤ (t : ℝ)}

/-- The domain `|s| ≤ t - 1` on which the round-`t` KT prediction is used.
For `t = 0` this set is empty, matching the fact that the prediction formula
has a factor `1 / t`.

Paper equation `eq:kt-prediction`.
-/
def ktPredictionDomain (t : ℕ) : Set ℝ :=
  {s | |s| ≤ (t : ℝ) - 1}

/-- The scalar KT potential
`F_t^KT(s) = η 2^t Γ((t+1+s)/2) Γ((t+1-s)/2) / (π Γ(t+1))`.

We suppress the endowment dependency in the notation for simplicity.
Its mathematical interface always carries `s ∈ ktPotentialDomain t`; the
total real-valued definition merely lets later statements use ordinary
functions rather than subtype coercions.

Paper equation `eq:kt-potential`.
-/
noncomputable def ktPotential (t : ℕ) (η s : ℝ) : ℝ :=
  η * (2 : ℝ) ^ t *
      (Real.Gamma (((t : ℝ) + 1 + s) / 2) *
        Real.Gamma (((t : ℝ) + 1 - s) / 2)) /
    (Real.pi * Real.Gamma ((t : ℝ) + 1))

/-- The round-`t` KT prediction `h_t^KT(s) = (s/t) F_{t-1}^KT(s)`.

The intended assumptions are `1 ≤ t` and `s ∈ ktPredictionDomain t`.

Paper equation `eq:kt-prediction`.
-/
noncomputable def ktPrediction (t : ℕ) (η s : ℝ) : ℝ :=
  s / (t : ℝ) * ktPotential (t - 1) η s

/-- The time-`T` Fenchel expression, restricted to reachable states
`s ∈ [-T,T]`.

This is the precise conjugate consumed by the trace proof: the terminal state
is known to lie in `ktReachableStateDomain T`, and that closed interval lies
strictly inside the Gamma potential's domain.  It therefore avoids assigning
mathematical meaning to the total Lean function beyond the paper domain.

Paper equation `eq:nodewise-kt-regret` and Corollary `cor:kt-network-regret`.
-/
noncomputable def ktConjugate (T : ℕ) (η v : ℝ) : ℝ :=
  sSup ((fun s : ℝ => v * s - ktPotential T η s) ''
    ktReachableStateDomain T)

/-- KT state after the first `t` feedback values.

With zero-based feedback, this is `S_t = -∑_{k<t} z_k`; in particular the
next action is chosen from this state before observing `z_t`.

Paper state recursion in Section `sec:kt-analysis`.
-/
def ktState (feedback : ℕ → ℝ) (t : ℕ) : ℝ :=
  -(∑ k ∈ Finset.range t, feedback k)

/-- The zero-based KT action trace.  Lean round `t` is paper round `t+1`, so
the action is `h_{t+1}^KT(S_t)`.

Paper recursion in Section `sec:kt-analysis`.
-/
noncomputable def ktAction (η : ℝ) (feedback : ℕ → ℝ) (t : ℕ) : ℝ :=
  ktPrediction (t + 1) η (ktState feedback t)

/-- Wealth-based KT, with initial wealth `η` and only earlier feedbacks. -/
noncomputable def ktWealth (η : ℝ) (feedback : ℕ → ℝ) : ℕ → ℝ
  | 0 => η
  | t + 1 => ktWealth η feedback t *
      (1 - feedback t * ktState feedback t / ((t : ℝ) + 1))

/-- The wealth-based action at paper round `t + 1`. -/
noncomputable def ktWealthAction (η : ℝ) (feedback : ℕ → ℝ) (t : ℕ) : ℝ :=
  ktState feedback t / ((t : ℝ) + 1) * ktWealth η feedback t

lemma ktWealth_succ (η : ℝ) (feedback : ℕ → ℝ) (t : ℕ) :
    ktWealth η feedback (t + 1) =
      ktWealth η feedback t - feedback t * ktWealthAction η feedback t := by
  simp only [ktWealth, ktWealthAction]
  ring

/-- Extend a finite feedback trace by zero.  `ktAction` at `t < T` only reads
indices below `t`, so the chosen tail value is immaterial.
-/
def extendFinFeedback {T : ℕ} (feedback : Fin T → ℝ) : ℕ → ℝ :=
  fun t => if ht : t < T then feedback ⟨t, ht⟩ else 0

/-- A finite action/feedback pair follows the KT recursion with endowment
`η` when each action is the KT prediction formed from earlier feedbacks.

Paper KT recursion and equation `eq:nodewise-kt-regret`.
-/
def IsKTTrace {T : ℕ} (η : ℝ) (action feedback : Fin T → ℝ) : Prop :=
  ∀ t, action t = ktAction η (extendFinFeedback feedback) t.val

/-- The finite trace of the wealth-based variant in `eq:wealth-based-kt`. -/
def IsWealthKTTrace {T : ℕ} (η : ℝ) (action feedback : Fin T → ℝ) : Prop :=
  ∀ t, action t = ktWealthAction η (extendFinFeedback feedback) t.val

/-- The exponential rate along an interior linear state ray.

For `0 < s < 1` and bounded shifts `b_t`, the paper obtains
`log h_t^KT(st+b_t) = t * ktRate s - (1/2) log t + O(1)`.

Paper equation `eq:kt-growth`.
-/
noncomputable def ktRate (s : ℝ) : ℝ :=
  ((1 + s) / 2) * Real.log (1 + s) +
    ((1 - s) / 2) * Real.log (1 - s)

/-- Reachable states lie strictly inside the corresponding potential domain.

The domain after `eq:kt-potential` contains every reachable state.
-/
lemma ktReachableStateDomain_subset_potentialDomain (t : ℕ) :
    ktReachableStateDomain t ⊆ ktPotentialDomain t := by
  intro s hs
  change |s| ≤ (t : ℝ) at hs
  change |s| < (t : ℝ) + 1
  linarith

/-- A legal prediction state belongs to the preceding potential's open
domain.
-/
lemma ktPredictionDomain_subset_previous_potentialDomain
    {t : ℕ} (ht : 1 ≤ t) :
    ktPredictionDomain t ⊆ ktPotentialDomain (t - 1) := by
  intro s hs
  change |s| ≤ (t : ℝ) - 1 at hs
  change |s| < ((t - 1 : ℕ) : ℝ) + 1
  rw [Nat.cast_sub ht]
  norm_num
  linarith

/-- Shifting a legal round-`t` prediction state by either endpoint feedback
keeps it in the time-`t` potential domain.

This supports paper equation `eq:nodewise-kt-regret`.
-/
lemma ktPredictionDomain_shift_mem_potentialDomain
    {t : ℕ} (_ht : 1 ≤ t) {s : ℝ} (hs : s ∈ ktPredictionDomain t) :
    s + 1 ∈ ktPotentialDomain t ∧ s - 1 ∈ ktPotentialDomain t := by
  change |s| ≤ (t : ℝ) - 1 at hs
  change |s + 1| < (t : ℝ) + 1 ∧ |s - 1| < (t : ℝ) + 1
  rcases abs_le.mp hs with ⟨hslow, hshigh⟩
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The initial KT potential equals its endowment.

This is the initial term in the telescoping argument for
paper equation `eq:nodewise-kt-regret`.
-/
lemma ktPotential_zero_zero (η : ℝ) :
    ktPotential 0 η 0 = η := by
  rw [ktPotential]
  norm_num [Real.Gamma_one_half_eq]
  rw [Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
  field_simp

/-- One step of the KT state recursion.

Paper recursion: `S_t = S_{t-1} - z_t`.
-/
lemma ktState_succ (feedback : ℕ → ℝ) (t : ℕ) :
    ktState feedback (t + 1) = ktState feedback t - feedback t := by
  simp [ktState, Finset.sum_range_succ]
  ring

/-- Unit-bounded feedback keeps the state in the closed reachable interval.
-/
lemma ktState_mem_reachableStateDomain
    (feedback : ℕ → ℝ) (t : ℕ)
    (hfeedback : ∀ k < t, |feedback k| ≤ 1) :
    ktState feedback t ∈ ktReachableStateDomain t := by
  change |ktState feedback t| ≤ (t : ℝ)
  rw [ktState, abs_neg]
  calc
    |(∑ k ∈ Finset.range t, feedback k)| ≤
        ∑ k ∈ Finset.range t, |feedback k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range t, (1 : ℝ) := by
      gcongr with k hk
      exact hfeedback k (Finset.mem_range.mp hk)
    _ = t := by simp

/-- Absolute-value form of the reachable-state estimate.
-/
lemma ktState_bound
    (feedback : ℕ → ℝ) (t : ℕ)
    (hfeedback : ∀ k < t, |feedback k| ≤ 1) :
    |ktState feedback t| ≤ (t : ℝ) :=
  ktState_mem_reachableStateDomain feedback t hfeedback

/-- The positive-shift Gamma recurrence
`F_t^KT(s+1) = ((t+s)/t) F_{t-1}^KT(s)` on the reachable prediction domain.
-/
lemma ktPotential_shift_add_one
    {t : ℕ} (ht : 1 ≤ t) {η s : ℝ} (hη : 0 < η)
    (hs : s ∈ ktPredictionDomain t) :
    ktPotential t η (s + 1) =
      (((t : ℝ) + s) / (t : ℝ)) * ktPotential (t - 1) η s := by
  have htR : (0 : ℝ) < t := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hplus : 0 < ((t : ℝ) + s) / 2 := by
    change |s| ≤ (t : ℝ) - 1 at hs
    have := (abs_le.mp hs).1
    linarith
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt htR
  rw [ktPotential, ktPotential]
  rw [show (((t : ℝ) + 1 + (s + 1)) / 2) =
      (((t : ℝ) + s) / 2) + 1 by ring]
  rw [Real.Gamma_add_one (ne_of_gt hplus)]
  rw [show ((t : ℝ) + 1) = (t : ℝ) + 1 by rfl,
    Real.Gamma_add_one ht0]
  have hpow : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [Nat.cast_sub ht, hpow]
  norm_num
  field_simp

/-- The negative-shift Gamma recurrence
`F_t^KT(s-1) = ((t-s)/t) F_{t-1}^KT(s)` on the reachable prediction domain.
-/
lemma ktPotential_shift_sub_one
    {t : ℕ} (ht : 1 ≤ t) {η s : ℝ} (hη : 0 < η)
    (hs : s ∈ ktPredictionDomain t) :
    ktPotential t η (s - 1) =
      (((t : ℝ) - s) / (t : ℝ)) * ktPotential (t - 1) η s := by
  have htR : (0 : ℝ) < t := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hminus : 0 < ((t : ℝ) - s) / 2 := by
    change |s| ≤ (t : ℝ) - 1 at hs
    have := (abs_le.mp hs).2
    linarith
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt htR
  rw [ktPotential, ktPotential]
  rw [show (((t : ℝ) + 1 - (s - 1)) / 2) =
      (((t : ℝ) - s) / 2) + 1 by ring]
  rw [Real.Gamma_add_one (ne_of_gt hminus)]
  rw [show ((t : ℝ) + 1) = (t : ℝ) + 1 by rfl,
    Real.Gamma_add_one ht0]
  have hpow : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [Nat.cast_sub ht, hpow]
  norm_num
  field_simp

/-- The preceding potential is the half-sum of the two endpoint potentials.
-/
lemma ktPotential_eq_half_sum
    {t : ℕ} (ht : 1 ≤ t) {η s : ℝ} (hη : 0 < η)
    (hs : s ∈ ktPredictionDomain t) :
    ktPotential (t - 1) η s =
      (ktPotential t η (s + 1) + ktPotential t η (s - 1)) / 2 := by
  rw [ktPotential_shift_add_one ht hη hs, ktPotential_shift_sub_one ht hη hs]
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  field_simp
  ring

/-- The KT prediction is the half-difference of the two endpoint potentials.
-/
lemma ktPrediction_eq_half_difference
    {t : ℕ} (ht : 1 ≤ t) {η s : ℝ} (hη : 0 < η)
    (hs : s ∈ ktPredictionDomain t) :
    ktPrediction t η s =
      (ktPotential t η (s + 1) - ktPotential t η (s - 1)) / 2 := by
  rw [ktPotential_shift_add_one ht hη hs, ktPotential_shift_sub_one ht hη hs]
  rw [ktPrediction]
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  field_simp
  ring

/-- The KT potential is convex on its stated open Gamma domain.

The one-step potential inequality uses this convexity to interpolate
between endpoint feedbacks.
-/
lemma ktPotential_convexOn (t : ℕ) {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ (ktPotentialDomain t) (ktPotential t η) := by
  let A : ℝ := (t : ℝ) + 1
  let gp : ℝ → ℝ := fun s => Real.log (Real.Gamma ((A + s) / 2))
  let gm : ℝ → ℝ := fun s => Real.log (Real.Gamma ((A - s) / 2))
  have hdom : Convex ℝ (ktPotentialDomain t) := by
    have hset : ktPotentialDomain t =
        Set.Ioo (-((t : ℝ) + 1)) ((t : ℝ) + 1) := by
      ext s
      simp only [ktPotentialDomain, Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
    rw [hset]
    exact convex_Ioo _ _
  have hgp : ConvexOn ℝ (ktPotentialDomain t) gp := by
    refine convexOn_iff_forall_pos.mpr ⟨hdom, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 0 < (A + x) / 2 := by
      change |x| < (t : ℝ) + 1 at hx
      dsimp [A]
      linarith [abs_lt.mp hx |>.1]
    have hy' : 0 < (A + y) / 2 := by
      change |y| < (t : ℝ) + 1 at hy
      dsimp [A]
      linarith [abs_lt.mp hy |>.1]
    have h := Real.convexOn_log_Gamma.2 hx' hy' ha.le hb.le hab
    dsimp [gp] at ⊢
    have heq : (A + (a * x + b * y)) / 2 =
        a * ((A + x) / 2) + b * ((A + y) / 2) := by
      calc
        _ = ((a + b) * A + a * x + b * y) / 2 := by rw [hab]; ring
        _ = _ := by ring
    rw [heq]
    simpa only [Function.comp_apply, smul_eq_mul] using h
  have hgm : ConvexOn ℝ (ktPotentialDomain t) gm := by
    refine convexOn_iff_forall_pos.mpr ⟨hdom, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 0 < (A - x) / 2 := by
      change |x| < (t : ℝ) + 1 at hx
      dsimp [A]
      linarith [abs_lt.mp hx |>.2]
    have hy' : 0 < (A - y) / 2 := by
      change |y| < (t : ℝ) + 1 at hy
      dsimp [A]
      linarith [abs_lt.mp hy |>.2]
    have h := Real.convexOn_log_Gamma.2 hx' hy' ha.le hb.le hab
    dsimp [gm] at ⊢
    have heq : (A - (a * x + b * y)) / 2 =
        a * ((A - x) / 2) + b * ((A - y) / 2) := by
      calc
        _ = ((a + b) * A - a * x - b * y) / 2 := by rw [hab]; ring
        _ = _ := by ring
    rw [heq]
    simpa only [Function.comp_apply, smul_eq_mul] using h
  have hlog : ConvexOn ℝ (ktPotentialDomain t) (fun s => gp s + gm s) :=
    hgp.add hgm
  have hexp : ConvexOn ℝ (ktPotentialDomain t)
      (fun s => Real.exp (gp s + gm s)) := by
    refine convexOn_iff_forall_pos.mpr ⟨hdom, ?_⟩
    intro x hx y hy a b ha hb hab
    have hlog' := hlog.2 hx hy ha.le hb.le hab
    calc
      Real.exp (gp (a • x + b • y) + gm (a • x + b • y)) ≤
          Real.exp (a • (gp x + gm x) + b • (gp y + gm y)) :=
        Real.exp_le_exp.mpr hlog'
      _ ≤ a • Real.exp (gp x + gm x) + b • Real.exp (gp y + gm y) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  let C : ℝ := η * (2 : ℝ) ^ t /
    (Real.pi * Real.Gamma ((t : ℝ) + 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine (hexp.smul hC).congr ?_
  intro s hs
  change C • Real.exp (gp s + gm s) = ktPotential t η s
  have hp : 0 < Real.Gamma ((A + s) / 2) := by
    apply Real.Gamma_pos_of_pos
    change |s| < (t : ℝ) + 1 at hs
    dsimp [A]
    linarith [abs_lt.mp hs |>.1]
  have hm : 0 < Real.Gamma ((A - s) / 2) := by
    apply Real.Gamma_pos_of_pos
    change |s| < (t : ℝ) + 1 at hs
    dsimp [A]
    linarith [abs_lt.mp hs |>.2]
  rw [Real.exp_add, Real.exp_log hp, Real.exp_log hm]
  simp only [smul_eq_mul]
  dsimp [C, gp, gm, A]
  rw [ktPotential]
  ring

/-- The one-step KT potential inequality for every `z ∈ [-1,1]`.

The proof writes `s-z` as the convex combination of `s+1` and `s-1`
with weights `(1-z)/2` and `(1+z)/2`, applies
`ktPotential_convexOn`, then substitutes the half-sum and half-difference
identities.
-/
lemma kt_one_step
    {t : ℕ} (ht : 1 ≤ t) {η s z : ℝ} (hη : 0 < η)
    (hs : s ∈ ktPredictionDomain t) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    ktPotential (t - 1) η s - z * ktPrediction t η s ≥
      ktPotential t η (s - z) := by
  rcases ktPredictionDomain_shift_mem_potentialDomain ht hs with ⟨hplus, hminus⟩
  have ha : 0 ≤ (1 - z) / 2 := by linarith [hz.2]
  have hb : 0 ≤ (1 + z) / 2 := by linarith [hz.1]
  have hab : (1 - z) / 2 + (1 + z) / 2 = (1 : ℝ) := by ring
  have hconv := (ktPotential_convexOn t hη).2 hplus hminus ha hb hab
  have hcomb : ((1 - z) / 2) • (s + 1) + ((1 + z) / 2) • (s - 1) = s - z := by
    ring
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  rw [ktPotential_eq_half_sum ht hη hs, ktPrediction_eq_half_difference ht hη hs]
  calc
    (ktPotential t η (s + 1) + ktPotential t η (s - 1)) / 2 -
        z * ((ktPotential t η (s + 1) - ktPotential t η (s - 1)) / 2) =
      (1 - z) / 2 * ktPotential t η (s + 1) +
        (1 + z) / 2 * ktPotential t η (s - 1) := by ring
    _ ≥ ktPotential t η (s - z) := hconv

/-- Telescoping the one-step inequalities leaves initial wealth minus terminal
potential.

This supports paper equation `eq:nodewise-kt-regret`.
-/
theorem kt_telescope
    (T : ℕ) {η : ℝ} (hη : 0 < η) (feedback : ℕ → ℝ)
    (hfeedback : ∀ t < T, |feedback t| ≤ 1) :
    ∑ t ∈ Finset.range T, feedback t * ktAction η feedback t ≤
      η - ktPotential T η (ktState feedback T) := by
  induction T with
  | zero =>
      simp [ktState, ktPotential_zero_zero]
  | succ T ih =>
      have hprevious : ∀ t < T, |feedback t| ≤ 1 := by
        intro t ht
        exact hfeedback t (Nat.lt_succ_of_lt ht)
      have hih := ih hprevious
      have hstate := ktState_bound feedback T hprevious
      have hs : ktState feedback T ∈ ktPredictionDomain (T + 1) := by
        change |ktState feedback T| ≤ ((T + 1 : ℕ) : ℝ) - 1
        norm_num
        exact hstate
      have hzabs := hfeedback T (Nat.lt_succ_self T)
      have hz : feedback T ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hzabs
      have hstep := kt_one_step (Nat.succ_pos T) hη hs hz
      change ktPotential T η (ktState feedback T) -
          feedback T * ktAction η feedback T ≥
        ktPotential (T + 1) η (ktState feedback T - feedback T) at hstep
      rw [Finset.sum_range_succ, ktState_succ]
      nlinarith

/-- Restricted Fenchel--Young inequality at any reachable state.
-/
lemma kt_fenchel_young_reachable
    (T : ℕ) {η v s : ℝ} (hη : 0 < η)
    (hs : s ∈ ktReachableStateDomain T) :
    v * s - ktPotential T η s ≤ ktConjugate T η v := by
  have potential_pos : ∀ r ∈ ktReachableStateDomain T,
      0 < ktPotential T η r := by
    intro r hr
    have hrdom := ktReachableStateDomain_subset_potentialDomain T hr
    change |r| < (T : ℝ) + 1 at hrdom
    unfold ktPotential
    have hp : 0 < ((T : ℝ) + 1 + r) / 2 := by
      linarith [abs_lt.mp hrdom |>.1]
    have hm : 0 < ((T : ℝ) + 1 - r) / 2 := by
      linarith [abs_lt.mp hrdom |>.2]
    have hT : 0 < (T : ℝ) + 1 := by positivity
    positivity
  have hbdd : BddAbove ((fun r : ℝ => v * r - ktPotential T η r) ''
      ktReachableStateDomain T) := by
    refine ⟨|v| * (T : ℝ), ?_⟩
    rintro y ⟨r, hr, rfl⟩
    change |r| ≤ (T : ℝ) at hr
    calc
      v * r - ktPotential T η r ≤ v * r :=
        sub_le_self _ (potential_pos r hr).le
      _ ≤ |v * r| := le_abs_self _
      _ = |v| * |r| := abs_mul _ _
      _ ≤ |v| * (T : ℝ) := mul_le_mul_of_nonneg_left hr (abs_nonneg v)
  exact le_csSup hbdd ⟨s, hs, rfl⟩

/-- Range-sum form of nodewise KT regret.

The proof combines `kt_telescope`, the identity
`S_T = -∑_{t<T} z_t`, and `kt_fenchel_young_reachable`.

Paper equation `eq:nodewise-kt-regret`.
-/
theorem kt_local_regret_range
    (T : ℕ) {η : ℝ} (hη : 0 < η) (feedback : ℕ → ℝ)
    (hfeedback : ∀ t < T, |feedback t| ≤ 1) (v : ℝ) :
    ∑ t ∈ Finset.range T, feedback t * (ktAction η feedback t - v) ≤
      η + ktConjugate T η v := by
  have htelescope := kt_telescope T hη feedback hfeedback
  have hstate := ktState_mem_reachableStateDomain feedback T hfeedback
  have hfenchel := kt_fenchel_young_reachable T hη hstate (v := v)
  have hrewrite :
      ∑ t ∈ Finset.range T, feedback t * (ktAction η feedback t - v) =
        (∑ t ∈ Finset.range T, feedback t * ktAction η feedback t) +
          v * ktState feedback T := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp only [ktState]
    rw [← Finset.sum_mul]
    ring
  rw [hrewrite]
  linarith

/-- `Fin T` form of the nodewise KT regret theorem, packaged in the
black-box learner interface `RealizedRegretBound`.

Paper equation `eq:nodewise-kt-regret`.
-/
theorem kt_local_regret
    {T : ℕ} {η : ℝ} (hη : 0 < η) (feedback : Fin T → ℝ)
    (hfeedback : ∀ t, |feedback t| ≤ 1) :
    RealizedRegretBound
      (fun t => ktAction η (extendFinFeedback feedback) t.val)
      feedback (fun v => η + ktConjugate T η v) := by
  intro v
  have hext : ∀ t < T, |extendFinFeedback feedback t| ≤ 1 := by
    intro t ht
    simp only [extendFinFeedback, dite_eq_left ht]
    exact hfeedback ⟨t, ht⟩
  have h := kt_local_regret_range T hη (extendFinFeedback feedback) hext v
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [extendFinFeedback] using h

/-- Wealth-based KT dominates the same potential as potential-based KT. -/
theorem ktWealth_potential_lower_bound
    (T : ℕ) {η : ℝ} (hη : 0 < η) (feedback : ℕ → ℝ)
    (hfeedback : ∀ t < T, |feedback t| ≤ 1) :
    ktPotential T η (ktState feedback T) ≤ ktWealth η feedback T := by
  induction T with
  | zero => simp [ktState, ktPotential_zero_zero, ktWealth]
  | succ T ih =>
      have hprevious : ∀ t < T, |feedback t| ≤ 1 := fun t ht =>
        hfeedback t (Nat.lt_succ_of_lt ht)
      have hstate := ktState_bound feedback T hprevious
      have hz := hfeedback T (Nat.lt_succ_self T)
      have hdenom : 0 < (T : ℝ) + 1 := by positivity
      have hprod : feedback T * ktState feedback T ≤ (T : ℝ) := by
        calc
          feedback T * ktState feedback T ≤ |feedback T * ktState feedback T| :=
            le_abs_self _
          _ = |feedback T| * |ktState feedback T| := abs_mul _ _
          _ ≤ 1 * (T : ℝ) := mul_le_mul hz hstate (abs_nonneg _) (by norm_num)
          _ = (T : ℝ) := one_mul _
      have hfactor : 0 ≤ 1 - feedback T * ktState feedback T / ((T : ℝ) + 1) := by
        have := (div_le_one hdenom).2 (hprod.trans (by linarith))
        linarith
      have hs : ktState feedback T ∈ ktPredictionDomain (T + 1) := by
        simpa [ktPredictionDomain] using hstate
      have hstep := kt_one_step (Nat.succ_pos T) hη hs (abs_le.mp hz)
      rw [ktState_succ]
      calc
        ktPotential (T + 1) η (ktState feedback T - feedback T) ≤
            ktPotential T η (ktState feedback T) *
              (1 - feedback T * ktState feedback T / ((T : ℝ) + 1)) := by
          simp only [ktPrediction, Nat.succ_sub_one, Nat.cast_succ] at hstep
          convert hstep using 1; ring
        _ ≤ ktWealth η feedback T *
              (1 - feedback T * ktState feedback T / ((T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (ih hprevious) hfactor
        _ = ktWealth η feedback (T + 1) := rfl

/-- The wealth recursion exactly accounts for cumulative linear loss. -/
theorem ktWealth_telescope (T : ℕ) (η : ℝ) (feedback : ℕ → ℝ) :
    ∑ t ∈ Finset.range T, feedback t * ktWealthAction η feedback t =
      η - ktWealth η feedback T := by
  induction T with
  | zero => simp [ktWealth]
  | succ T ih => rw [Finset.sum_range_succ, ih, ktWealth_succ]; ring

/-- Wealth-based KT has the same restricted-conjugate regret certificate. -/
theorem kt_wealth_local_regret_range
    (T : ℕ) {η : ℝ} (hη : 0 < η) (feedback : ℕ → ℝ)
    (hfeedback : ∀ t < T, |feedback t| ≤ 1) (v : ℝ) :
    ∑ t ∈ Finset.range T, feedback t * (ktWealthAction η feedback t - v) ≤
      η + ktConjugate T η v := by
  have hwealth := ktWealth_potential_lower_bound T hη feedback hfeedback
  have hfenchel := kt_fenchel_young_reachable T hη
    (ktState_mem_reachableStateDomain feedback T hfeedback) (v := v)
  have hrewrite :
      ∑ t ∈ Finset.range T, feedback t * (ktWealthAction η feedback t - v) =
        (∑ t ∈ Finset.range T, feedback t * ktWealthAction η feedback t) +
          v * ktState feedback T := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp only [ktState]
    rw [← Finset.sum_mul]
    ring
  rw [hrewrite, ktWealth_telescope]
  linarith

theorem kt_wealth_local_regret
    {T : ℕ} {η : ℝ} (hη : 0 < η) (feedback : Fin T → ℝ)
    (hfeedback : ∀ t, |feedback t| ≤ 1) :
    RealizedRegretBound
      (fun t => ktWealthAction η (extendFinFeedback feedback) t.val)
      feedback (fun v => η + ktConjugate T η v) := by
  intro v
  have hext : ∀ t < T, |extendFinFeedback feedback t| ≤ 1 := by
    intro t ht
    simpa only [extendFinFeedback, dite_eq_left ht] using hfeedback ⟨t, ht⟩
  have h := kt_wealth_local_regret_range T hη (extendFinFeedback feedback) hext v
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [extendFinFeedback] using h

/-- The explicit KT comparator envelope from the conjugate estimate.

The theorem using this expression assumes `1 ≤ T` and `0 < η`, so every
division and square root has the intended positive mathematical domain.

Paper proof of Corollary `cor:kt-network-regret`.
-/
noncomputable def ktEnvelope (T : ℕ) (η v : ℝ) : ℝ :=
  |v| * Real.sqrt
      ((T : ℝ) * Real.log
        (1 + 24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2)) +
    η * (1 - 1 /
      (Real.exp 1 * Real.sqrt (Real.pi * (T : ℝ))))

private lemma logGamma_symm_quadratic_lower
    {a x : ℝ} (ha : 0 < a) (hx : |x| < a) :
    x ^ 2 / a ≤
      Real.log (Real.Gamma (a + x)) + Real.log (Real.Gamma (a - x)) -
        2 * Real.log (Real.Gamma a) := by
  let L : ℕ → ℝ := fun n =>
    Real.BohrMollerup.logGammaSeq (a + x) n +
      Real.BohrMollerup.logGammaSeq (a - x) n -
        2 * Real.BohrMollerup.logGammaSeq a n
  let lower : ℕ → ℝ := fun n =>
    x ^ 2 * (1 / a - 1 / (a + (n : ℝ) + 1))
  have hplus : 0 < a + x := by linarith [abs_lt.mp hx |>.1]
  have hminus : 0 < a - x := by linarith [abs_lt.mp hx |>.2]
  have hterm (m : ℕ) :
      x ^ 2 / (a + (m : ℝ)) ^ 2 ≤
        2 * Real.log (a + (m : ℝ)) -
          Real.log (a + x + (m : ℝ)) -
          Real.log (a - x + (m : ℝ)) := by
    let u : ℝ := a + (m : ℝ)
    have hu : 0 < u := by dsimp [u]; positivity
    have hxu : |x| < u := by
      apply lt_of_lt_of_le hx
      dsimp [u]
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hratio_nonneg : 0 ≤ x ^ 2 / u ^ 2 := by positivity
    have hratio_lt : x ^ 2 / u ^ 2 < 1 := by
      apply (div_lt_one (sq_pos_of_pos hu)).2
      simpa [sq_abs] using
        (sq_lt_sq₀ (abs_nonneg x) hu.le).2 (by simpa [abs_of_pos hu] using hxu)
    have hlogbound : x ^ 2 / u ^ 2 ≤ -Real.log (1 - x ^ 2 / u ^ 2) := by
      have h := Real.one_sub_inv_le_log_of_pos
        (inv_pos.mpr (sub_pos.mpr hratio_lt))
      rw [inv_inv, Real.log_inv] at h
      linarith
    have hlogeq : -Real.log (1 - x ^ 2 / u ^ 2) =
        2 * Real.log u - Real.log (u + x) - Real.log (u - x) := by
      have hup : 0 < u + x := by linarith [abs_lt.mp hxu |>.1]
      have hum : 0 < u - x := by linarith [abs_lt.mp hxu |>.2]
      rw [show 1 - x ^ 2 / u ^ 2 = (u + x) * (u - x) / u ^ 2 by
        field_simp [hu.ne']; ring]
      rw [Real.log_div (mul_ne_zero hup.ne' hum.ne') (pow_ne_zero 2 hu.ne'),
        Real.log_mul hup.ne' hum.ne', Real.log_pow]
      ring
    calc
      x ^ 2 / (a + (m : ℝ)) ^ 2 ≤
          -Real.log (1 - x ^ 2 / (a + (m : ℝ)) ^ 2) := by
        simpa [u] using hlogbound
      _ = 2 * Real.log (a + (m : ℝ)) -
          Real.log (a + x + (m : ℝ)) -
          Real.log (a - x + (m : ℝ)) := by
        rw [hlogeq]
        dsimp [u]
        congr 2 <;> ring_nf
  have hrecip (m : ℕ) :
      1 / (a + (m : ℝ)) - 1 / (a + (m : ℝ) + 1) ≤
        1 / (a + (m : ℝ)) ^ 2 := by
    have hu : 0 < a + (m : ℝ) := by positivity
    field_simp [hu.ne', (ne_of_gt (by positivity : 0 < a + (m : ℝ) + 1))]
    nlinarith
  have hfinite (n : ℕ) : lower n ≤ L n := by
    have hsumTerm := Finset.sum_le_sum fun m (_hm : m ∈ Finset.range (n + 1)) =>
      hterm m
    have hsumRecip := Finset.sum_le_sum fun m (_hm : m ∈ Finset.range (n + 1)) =>
      hrecip m
    have hxnonneg : 0 ≤ x ^ 2 := sq_nonneg x
    have hscaled := mul_le_mul_of_nonneg_left hsumRecip hxnonneg
    have htel : (∑ m ∈ Finset.range (n + 1),
        (1 / (a + (m : ℝ)) - 1 / (a + (m : ℝ) + 1))) =
        1 / a - 1 / (a + (n : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
        Finset.sum_range_sub' (fun m : ℕ => 1 / (a + (m : ℝ))) (n + 1)
    have hscaled' : lower n ≤
        ∑ m ∈ Finset.range (n + 1), x ^ 2 / (a + (m : ℝ)) ^ 2 := by
      calc
        lower n = x ^ 2 * ∑ m ∈ Finset.range (n + 1),
            (1 / (a + (m : ℝ)) - 1 / (a + (m : ℝ) + 1)) := by
          rw [htel]
        _ ≤ x ^ 2 * ∑ m ∈ Finset.range (n + 1),
            1 / (a + (m : ℝ)) ^ 2 := hscaled
        _ = ∑ m ∈ Finset.range (n + 1), x ^ 2 / (a + (m : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
    have hidentity : L n = ∑ m ∈ Finset.range (n + 1),
        (2 * Real.log (a + (m : ℝ)) -
          Real.log (a + x + (m : ℝ)) -
          Real.log (a - x + (m : ℝ))) := by
      dsimp [L, Real.BohrMollerup.logGammaSeq]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hidentity]
    exact hscaled'.trans hsumTerm
  have hL : Tendsto L atTop (nhds (Real.log (Real.Gamma (a + x)) +
      Real.log (Real.Gamma (a - x)) - 2 * Real.log (Real.Gamma a))) := by
    dsimp [L]
    exact ((Real.BohrMollerup.tendsto_log_gamma hplus).add
      (Real.BohrMollerup.tendsto_log_gamma hminus)).sub
        ((Real.BohrMollerup.tendsto_log_gamma ha).const_mul 2)
  have hden : Tendsto (fun n : ℕ => 1 / (a + (n : ℝ) + 1)) atTop (nhds 0) := by
    convert tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)) using 1
    funext n
    rw [one_div]
    rfl
  have hlower : Tendsto lower atTop (nhds (x ^ 2 / a)) := by
    dsimp [lower]
    convert (tendsto_const_nhds.sub hden).const_mul (x ^ 2) using 1
    all_goals ring_nf
  exact le_of_tendsto_of_tendsto hlower hL (Eventually.of_forall hfinite)

private lemma ktPotential_add_two_zero (n : ℕ) (η : ℝ) :
    ktPotential (n + 2) η 0 =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ktPotential n η 0 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ktPotential, ktPotential]
  push_cast
  rw [show ((n : ℝ) + 2 + 1 + 0) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
    show ((n : ℝ) + 2 + 1 - 0) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
    Real.Gamma_add_one (by positivity : ((n : ℝ) + 1) / 2 ≠ 0),
    show (n : ℝ) + 2 + 1 = ((n : ℝ) + 1) + 1 + 1 by ring,
    Real.Gamma_add_one (by positivity : (n : ℝ) + 1 + 1 ≠ 0),
    Real.Gamma_add_one hn1.ne',
    show (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n by rw [pow_add]; norm_num; ring]
  field_simp [Real.pi_ne_zero, (Real.Gamma_pos_of_pos hn1).ne']
  ring_nf

private lemma ktPotential_zero_step_lower
    (n : ℕ) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    η / (2 * Real.sqrt ((n : ℝ) + 2)) ≤
      ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (η / (2 * Real.sqrt (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hsquares :
      (((n : ℝ) + 2) * Real.sqrt (n : ℝ)) ^ 2 ≤
        (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le,
      Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 2)]
    nlinarith
  have hcross :
      ((n : ℝ) + 2) * Real.sqrt (n : ℝ) ≤
        ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2) :=
    (sq_le_sq₀ (by positivity) (by positivity)).1 hsquares
  have hratio : 1 / (2 * Real.sqrt ((n : ℝ) + 2)) ≤
      ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (1 / (2 * Real.sqrt (n : ℝ))) := by
    rw [show ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (1 / (2 * Real.sqrt (n : ℝ))) =
        ((n : ℝ) + 1) /
          (((n : ℝ) + 2) * (2 * Real.sqrt (n : ℝ))) by
            field_simp [hsqrtn.ne', (by positivity : (n : ℝ) + 2 ≠ 0)]]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt ((n : ℝ) + 2))
      (by positivity : 0 < ((n : ℝ) + 2) * (2 * Real.sqrt (n : ℝ)))).2
    nlinarith
  calc
    η / (2 * Real.sqrt ((n : ℝ) + 2)) =
        η * (1 / (2 * Real.sqrt ((n : ℝ) + 2))) := by ring
    _ ≤ η * (((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (1 / (2 * Real.sqrt (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hratio hη.le
    _ = ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (η / (2 * Real.sqrt (n : ℝ))) := by ring

private lemma ktPotential_zero_lower
    (T : ℕ) (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) :
    η / (2 * Real.sqrt (T : ℝ)) ≤ ktPotential T η 0 := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
      by_cases hT1 : T = 1
      · subst T
        rw [ktPotential]
        norm_num
        have hpi : Real.pi < 4 := Real.pi_lt_four
        apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2)
          (by positivity : (0 : ℝ) < Real.pi)).2
        nlinarith
      by_cases hT2 : T = 2
      · subst T
        rw [ktPotential_add_two_zero 0, ktPotential_zero_zero]
        norm_num
        have hsqrt : 1 ≤ Real.sqrt (2 : ℝ) := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_nonneg (2 : ℝ)]
        apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 : ℝ))).2
        nlinarith [mul_le_mul_of_nonneg_left hsqrt hη.le]
      have hT3 : 3 ≤ T := by omega
      let n := T - 2
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hnT : n < T := by dsimp [n]; omega
      have hih := ih n hnT hn
      have hstep := ktPotential_zero_step_lower n hn hη
      rw [show T = n + 2 by dsimp [n]; omega, ktPotential_add_two_zero]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        hstep.trans (mul_le_mul_of_nonneg_left hih (by positivity))

/-- Quantitative Gaussian lower bound on the reachable KT potential. -/
lemma ktPotential_gaussian_lower_bound
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    (s : ℝ) (hs : s ∈ ktReachableStateDomain T) :
    η / (Real.exp 1 * Real.sqrt (Real.pi * (T : ℝ))) *
        Real.exp (s ^ 2 / (2 * (T : ℝ))) ≤
      ktPotential T η s := by
  let a : ℝ := ((T : ℝ) + 1) / 2
  let x : ℝ := s / 2
  let q₀ : ℝ := s ^ 2 / (2 * ((T : ℝ) + 1))
  let q : ℝ := s ^ 2 / (2 * (T : ℝ))
  let C : ℝ := η * (2 : ℝ) ^ T /
    (Real.pi * Real.Gamma ((T : ℝ) + 1))
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsabs : |s| ≤ (T : ℝ) := hs
  have hx : |x| < a := by
    dsimp [x, a]
    rw [abs_div]
    norm_num
    linarith
  have hplusArg : 0 < a + x := by linarith [abs_lt.mp hx |>.1]
  have hminusArg : 0 < a - x := by linarith [abs_lt.mp hx |>.2]
  have hgamma0 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hgammaPlus : 0 < Real.Gamma (a + x) := Real.Gamma_pos_of_pos hplusArg
  have hgammaMinus : 0 < Real.Gamma (a - x) := Real.Gamma_pos_of_pos hminusArg
  have hlog := logGamma_symm_quadratic_lower ha hx
  have hlog' : q₀ ≤
      Real.log (Real.Gamma (a + x)) + Real.log (Real.Gamma (a - x)) -
        2 * Real.log (Real.Gamma a) := by
    convert hlog using 1
    dsimp [q₀, x, a]
    field_simp [(by positivity : (T : ℝ) + 1 ≠ 0)]
  have hratio : Real.exp q₀ ≤
      Real.Gamma (a + x) * Real.Gamma (a - x) / Real.Gamma a ^ 2 := by
    calc
      Real.exp q₀ ≤ Real.exp
          (Real.log (Real.Gamma (a + x)) + Real.log (Real.Gamma (a - x)) -
            2 * Real.log (Real.Gamma a)) := Real.exp_le_exp.mpr hlog'
      _ = Real.Gamma (a + x) * Real.Gamma (a - x) /
          Real.Gamma a ^ 2 := by
        rw [show 2 * Real.log (Real.Gamma a) =
            Real.log (Real.Gamma a) + Real.log (Real.Gamma a) by ring,
          Real.exp_sub, Real.exp_add, Real.exp_add,
          Real.exp_log hgammaPlus, Real.exp_log hgammaMinus,
          Real.exp_log hgamma0]
        ring
  have hprod : Real.Gamma a ^ 2 * Real.exp q₀ ≤
      Real.Gamma (a + x) * Real.Gamma (a - x) := by
    have := (le_div_iff₀ (sq_pos_of_pos hgamma0)).mp hratio
    nlinarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hradial : ktPotential T η 0 * Real.exp q₀ ≤ ktPotential T η s := by
    have hmul := mul_le_mul_of_nonneg_left hprod hC.le
    have hA0p : (((T : ℝ) + 1 + 0) / 2) = a := by dsimp [a]; ring
    have hA0m : (((T : ℝ) + 1 - 0) / 2) = a := by dsimp [a]; ring
    have hAp : (((T : ℝ) + 1 + s) / 2) = a + x := by dsimp [a, x]; ring
    have hAm : (((T : ℝ) + 1 - s) / 2) = a - x := by dsimp [a, x]; ring
    calc
      ktPotential T η 0 * Real.exp q₀ =
          C * (Real.Gamma a ^ 2 * Real.exp q₀) := by
        rw [ktPotential, hA0p, hA0m]
        dsimp [C]
        ring
      _ ≤ C * (Real.Gamma (a + x) * Real.Gamma (a - x)) := hmul
      _ = ktPotential T η s := by
        rw [ktPotential, hAp, hAm]
        dsimp [C]
        ring
  have hzero := ktPotential_zero_lower T hT hη
  have hlower₀ : η / (2 * Real.sqrt (T : ℝ)) * Real.exp q₀ ≤
      ktPotential T η s :=
    (mul_le_mul_of_nonneg_right hzero (Real.exp_pos q₀).le).trans hradial
  have hsSq : s ^ 2 ≤ (T : ℝ) ^ 2 := by
    simpa [sq_abs, abs_of_pos hTR] using
      (sq_le_sq₀ (abs_nonneg s) hTR.le).2 hsabs
  have hd : q - q₀ ≤ (1 : ℝ) / 2 := by
    dsimp [q, q₀]
    field_simp [hTR.ne', (by positivity : (T : ℝ) + 1 ≠ 0)]
    nlinarith
  have hexpDiff : Real.exp (q - q₀) ≤ Real.exp ((1 : ℝ) / 2) :=
    Real.exp_le_exp.mpr hd
  have hehalfSq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hsqrtPiSq : Real.sqrt Real.pi ^ 2 = Real.pi :=
    Real.sq_sqrt Real.pi_pos.le
  have hfour : (4 : ℝ) < Real.exp 1 * Real.pi := by
    have hsix : (6 : ℝ) < Real.exp 1 * Real.pi := by
      calc
        (6 : ℝ) = 2 * 3 := by norm_num
        _ < Real.exp 1 * 3 :=
          mul_lt_mul_of_pos_right Real.exp_one_gt_two (by norm_num)
        _ < Real.exp 1 * Real.pi :=
          mul_lt_mul_of_pos_left Real.pi_gt_three (Real.exp_pos 1)
    linarith
  have htwo : (2 : ℝ) ≤
      Real.exp ((1 : ℝ) / 2) * Real.sqrt Real.pi := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).1
    rw [mul_pow, hehalfSq, hsqrtPiSq]
    norm_num
    exact hfour.le
  have hconstant : Real.exp ((1 : ℝ) / 2) ≤
      Real.exp 1 * Real.sqrt Real.pi / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have hmul := mul_le_mul_of_nonneg_left htwo
      (Real.exp_pos ((1 : ℝ) / 2)).le
    calc
      Real.exp ((1 : ℝ) / 2) * 2 =
          Real.exp ((1 : ℝ) / 2) * 2 := rfl
      _ ≤ Real.exp ((1 : ℝ) / 2) *
          (Real.exp ((1 : ℝ) / 2) * Real.sqrt Real.pi) := by
        nlinarith
      _ = Real.exp 1 * Real.sqrt Real.pi := by rw [← hehalfSq]; ring
  have hexpDiff' : Real.exp (q - q₀) ≤
      Real.exp 1 * Real.sqrt Real.pi / 2 := hexpDiff.trans hconstant
  have hqFactor : Real.exp q = Real.exp q₀ * Real.exp (q - q₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTR
  have hsqrtPi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have htarget :
      η / (Real.exp 1 * Real.sqrt (Real.pi * (T : ℝ))) * Real.exp q ≤
        η / (2 * Real.sqrt (T : ℝ)) * Real.exp q₀ := by
    rw [Real.sqrt_mul Real.pi_pos.le, hqFactor]
    have hmul := mul_le_mul_of_nonneg_left hexpDiff'
      (by positivity : 0 ≤
        η * Real.exp q₀ /
          (Real.exp 1 * Real.sqrt Real.pi * Real.sqrt (T : ℝ)))
    calc
      η / (Real.exp 1 * (Real.sqrt Real.pi * Real.sqrt (T : ℝ))) *
          (Real.exp q₀ * Real.exp (q - q₀)) =
          η * Real.exp q₀ /
            (Real.exp 1 * Real.sqrt Real.pi * Real.sqrt (T : ℝ)) *
              Real.exp (q - q₀) := by ring
      _ ≤ η * Real.exp q₀ /
            (Real.exp 1 * Real.sqrt Real.pi * Real.sqrt (T : ℝ)) *
              (Real.exp 1 * Real.sqrt Real.pi / 2) := hmul
      _ = η / (2 * Real.sqrt (T : ℝ)) * Real.exp q₀ := by
        field_simp [Real.exp_ne_zero, hsqrtPi.ne', hsqrtT.ne']
  exact htarget.trans hlower₀

/-- Elementary upper bound on the Fenchel objective of a Gaussian
exponential. -/
lemma expQuadratic_fenchel_pointwise_bound
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x y : ℝ) :
    y * x - β * Real.exp (x ^ 2 / (2 * α)) ≤
      |y| * Real.sqrt
        (α * Real.log (1 + α * y ^ 2 / β ^ 2)) - β := by
  have normalized (w q : ℝ) (hw : 0 ≤ w) (hq : 0 ≤ q) :
      w * q - Real.exp (q ^ 2 / 2) ≤
        w * Real.sqrt (Real.log (1 + w ^ 2)) - 1 := by
    let r := Real.sqrt (Real.log (1 + w ^ 2))
    let E := Real.exp (r ^ 2 / 2)
    have hone : 1 ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg w]
    have hlog : 0 ≤ Real.log (1 + w ^ 2) := Real.log_nonneg hone
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = Real.log (1 + w ^ 2) := by
      dsimp [r]
      exact Real.sq_sqrt hlog
    have harg : 0 < 1 + w ^ 2 := by positivity
    have hE_sq : E ^ 2 = 1 + w ^ 2 := by
      dsimp [E]
      rw [pow_two, ← Real.exp_add]
      rw [show r ^ 2 / 2 + r ^ 2 / 2 = r ^ 2 by ring,
        hr_sq, Real.exp_log harg]
    have hE : 0 < E := by dsimp [E]; positivity
    have hE_one : 1 ≤ E := by nlinarith
    have hlog_lower : w ^ 2 / (1 + w ^ 2) ≤ Real.log (1 + w ^ 2) := by
      have hbasic := Real.le_log_one_add_of_nonneg (sq_nonneg w)
      have hden1 : 0 < 1 + w ^ 2 := by positivity
      have hden2 : 0 < w ^ 2 + 2 := by positivity
      calc
        w ^ 2 / (1 + w ^ 2) ≤ 2 * w ^ 2 / (w ^ 2 + 2) := by
          apply (div_le_div_iff₀ hden1 hden2).2
          nlinarith [sq_nonneg (w ^ 2)]
        _ ≤ Real.log (1 + w ^ 2) := by simpa [add_comm] using hbasic
    have hEr_sq : w ^ 2 ≤ (E * r) ^ 2 := by
      rw [mul_pow, hE_sq, hr_sq]
      simpa [mul_comm] using (div_le_iff₀ harg).1 hlog_lower
    have hEr : w ≤ E * r :=
      (sq_le_sq₀ hw (mul_nonneg hE.le hr)).1 hEr_sq
    by_cases hqr : q ≤ r
    · have hexp : 1 ≤ Real.exp (q ^ 2 / 2) :=
        Real.one_le_exp (by positivity)
      dsimp [r] at hqr ⊢
      nlinarith [mul_le_mul_of_nonneg_left hqr hw]
    · have hrq : r < q := lt_of_not_ge hqr
      let d := (q ^ 2 - r ^ 2) / 2
      have hd : 0 ≤ d := by dsimp [d]; nlinarith
      have hfactor : Real.exp (q ^ 2 / 2) = E * Real.exp d := by
        dsimp [E, d]
        rw [← Real.exp_add]
        congr 1
        ring
      have hcoef : w ≤ E * ((q + r) / 2) := by
        calc
          w ≤ E * r := hEr
          _ ≤ E * ((q + r) / 2) := by
            apply mul_le_mul_of_nonneg_left (by linarith) hE.le
      have hEd : w * (q - r) ≤ E * d := by
        have hmul := mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ q - r)
        dsimp [d]
        nlinarith
      have hexp_lower : 1 + d ≤ Real.exp d := by
        simpa [add_comm] using Real.add_one_le_exp d
      have hmain : 1 + w * (q - r) ≤ Real.exp (q ^ 2 / 2) := by
        rw [hfactor]
        calc
          1 + w * (q - r) ≤ E + E * d := add_le_add hE_one hEd
          _ = E * (1 + d) := by ring
          _ ≤ E * Real.exp d := mul_le_mul_of_nonneg_left hexp_lower hE.le
      nlinarith
  let sqrtAlpha := Real.sqrt α
  let w := sqrtAlpha * |y| / β
  let q := |x| / sqrtAlpha
  have hsqrtAlpha : 0 < sqrtAlpha := by dsimp [sqrtAlpha]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hnorm := normalized w q hw hq
  have hsqrtAlpha_sq : sqrtAlpha ^ 2 = α := by
    dsimp [sqrtAlpha]
    exact Real.sq_sqrt hα.le
  have hw_sq : w ^ 2 = α * y ^ 2 / β ^ 2 := by
    dsimp [w]
    rw [div_pow, mul_pow, sq_abs, hsqrtAlpha_sq]
  have hq_sq : q ^ 2 / 2 = x ^ 2 / (2 * α) := by
    dsimp [q]
    rw [div_pow, sq_abs, hsqrtAlpha_sq]
    field_simp [hα.ne']
  have hsqrt : sqrtAlpha * Real.sqrt (Real.log (1 + w ^ 2)) =
      Real.sqrt (α * Real.log (1 + α * y ^ 2 / β ^ 2)) := by
    rw [Real.sqrt_mul hα.le, ← hw_sq]
  have hscaled := mul_le_mul_of_nonneg_left hnorm hβ.le
  calc
    y * x - β * Real.exp (x ^ 2 / (2 * α)) ≤
        |y| * |x| - β * Real.exp (x ^ 2 / (2 * α)) := by
          have hprod : y * x ≤ |y| * |x| :=
            (le_abs_self (y * x)).trans_eq (abs_mul y x)
          linarith
    _ = β * (w * q - Real.exp (q ^ 2 / 2)) := by
      rw [hq_sq]
      dsimp [w, q]
      field_simp [hβ.ne', hsqrtAlpha.ne']
    _ ≤ β * (w * Real.sqrt (Real.log (1 + w ^ 2)) - 1) := hscaled
    _ = |y| * Real.sqrt
        (α * Real.log (1 + α * y ^ 2 / β ^ 2)) - β := by
      rw [← hsqrt]
      dsimp [w]
      field_simp [hβ.ne']

/-- Pointwise analytic estimate underlying the explicit KT conjugate bound.

This is the exact restricted-domain form of the external coin-betting
estimate cited by the paper.  Separating it from the supremum argument makes
the remaining order-theoretic proof routine.
-/
lemma kt_pointwise_envelope_bound
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    (v s : ℝ) (hs : s ∈ ktReachableStateDomain T) :
    v * s - ktPotential T η s ≤ ktEnvelope T η v - η := by
  have hTreal : 0 < (T : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  let denominator := Real.exp 1 * Real.sqrt (Real.pi * (T : ℝ))
  let base := η / denominator
  have hdenominator : 0 < denominator := by
    dsimp [denominator]
    positivity
  have hbase : 0 < base := div_pos hη hdenominator
  have hgauss := ktPotential_gaussian_lower_bound hT hη s hs
  change base * Real.exp (s ^ 2 / (2 * (T : ℝ))) ≤
    ktPotential T η s at hgauss
  have hfenchel := expQuadratic_fenchel_pointwise_bound hTreal hbase s v
  have he2 : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := by
    have he := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have hepi : Real.exp 1 ^ 2 * Real.pi < 24 := by
    calc
      Real.exp 1 ^ 2 * Real.pi < (2.7182818286 : ℝ) ^ 2 * Real.pi :=
        mul_lt_mul_of_pos_right he2 Real.pi_pos
      _ < (2.7182818286 : ℝ) ^ 2 * 3.15 :=
        mul_lt_mul_of_pos_left Real.pi_lt_d2 (by positivity)
      _ < 24 := by norm_num
  have hratio : (T : ℝ) * v ^ 2 / base ^ 2 ≤
      24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2 := by
    have hsqrtden : Real.sqrt ((T : ℝ) * Real.pi) ^ 2 =
        (T : ℝ) * Real.pi := Real.sq_sqrt (by positivity)
    dsimp [base, denominator]
    rw [div_pow]
    field_simp [hη.ne', hdenominator.ne']
    rw [hsqrtden]
    have hnonneg : 0 ≤ (T : ℝ) * v ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hepi.le hnonneg]
  have hlog : Real.log (1 + (T : ℝ) * v ^ 2 / base ^ 2) ≤
      Real.log (1 + 24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2) := by
    apply Real.strictMonoOn_log.monotoneOn
    · change 0 < 1 + (T : ℝ) * v ^ 2 / base ^ 2
      positivity
    · change 0 < 1 + 24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2
      positivity
    · linarith
  have hsqrt : Real.sqrt ((T : ℝ) *
      Real.log (1 + (T : ℝ) * v ^ 2 / base ^ 2)) ≤
      Real.sqrt ((T : ℝ) *
        Real.log (1 + 24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hlog hTreal.le
  calc
    v * s - ktPotential T η s ≤
        v * s - base * Real.exp (s ^ 2 / (2 * (T : ℝ))) := by linarith
    _ ≤ |v| * Real.sqrt ((T : ℝ) *
        Real.log (1 + (T : ℝ) * v ^ 2 / base ^ 2)) - base := hfenchel
    _ ≤ |v| * Real.sqrt ((T : ℝ) *
        Real.log (1 + 24 * (T : ℝ) ^ 2 * v ^ 2 / η ^ 2)) - base := by
          gcongr
    _ = ktEnvelope T η v - η := by
      unfold ktEnvelope
      dsimp [base, denominator]
      ring

/-- Explicit bound on the reachable-state KT conjugate.

The `T ≥ 1` premise makes explicit an assumption implicit in the displayed
paper bound's factor `sqrt (π T)`. The pointwise estimate applies throughout
the reachable interval over which the conjugate is taken.

Paper proof of Corollary `cor:kt-network-regret`.
-/
lemma kt_conjugate_bound
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) (v : ℝ) :
    η + ktConjugate T η v ≤ ktEnvelope T η v := by
  let objective : Set ℝ :=
    (fun s : ℝ => v * s - ktPotential T η s) '' ktReachableStateDomain T
  have hnonempty : objective.Nonempty := by
    refine ⟨v * 0 - ktPotential T η 0, 0, ?_, rfl⟩
    simp [ktReachableStateDomain]
  have hsup : sSup objective ≤ ktEnvelope T η v - η := by
    apply csSup_le hnonempty
    intro y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact kt_pointwise_envelope_bound hT hη v s hs
  unfold ktConjugate
  change η + sSup objective ≤ ktEnvelope T η v
  linarith

/-- The KT potential is linear in its endowment parameter.

The endowment scaling used in Section `sec:kt-analysis`.
-/
lemma ktPotential_endowment_linear (t : ℕ) (η s : ℝ) :
    ktPotential t η s = η * ktPotential t 1 s := by
  unfold ktPotential
  ring

/-- The KT prediction is linear in its endowment parameter.

The endowment scaling used in Section `sec:kt-analysis`.
-/
lemma ktPrediction_endowment_linear (t : ℕ) (η s : ℝ) :
    ktPrediction t η s = η * ktPrediction t 1 s := by
  rw [ktPrediction, ktPrediction, ktPotential_endowment_linear]
  ring

/-- The entire KT action trace is linear in endowment when the feedback trace
is held fixed.

The endowment scaling used in Section `sec:kt-analysis`.
-/
lemma ktAction_endowment_linear
    (t : ℕ) (η : ℝ) (feedback : ℕ → ℝ) :
    ktAction η feedback t = η * ktAction 1 feedback t := by
  exact ktPrediction_endowment_linear (t + 1) η (ktState feedback t)

/-- Positive rescaling of the potential induces the corresponding perspective
identity for the reachable-state conjugate.

This is not displayed separately in the paper, but it is the conjugate form
of the endowment linearity used in Section `sec:kt-analysis`.
-/
lemma ktConjugate_endowment_scaling
    (T : ℕ) {η : ℝ} (hη : 0 < η) (v : ℝ) :
    ktConjugate T η v = η * ktConjugate T 1 (v / η) := by
  let A : Set ℝ := (fun s : ℝ => v * s - ktPotential T η s) ''
    ktReachableStateDomain T
  let B : Set ℝ := (fun s : ℝ => (v / η) * s - ktPotential T 1 s) ''
    ktReachableStateDomain T
  have hobjective (s : ℝ) :
      v * s - ktPotential T η s =
        η * ((v / η) * s - ktPotential T 1 s) := by
    rw [ktPotential_endowment_linear]
    field_simp [hη.ne']
  have hpotential_pos : ∀ (endowment : ℝ), 0 < endowment →
      ∀ s ∈ ktReachableStateDomain T, 0 < ktPotential T endowment s := by
    intro endowment hendowment s hs
    have hsdom := ktReachableStateDomain_subset_potentialDomain T hs
    change |s| < (T : ℝ) + 1 at hsdom
    unfold ktPotential
    have hp : 0 < ((T : ℝ) + 1 + s) / 2 := by
      linarith [abs_lt.mp hsdom |>.1]
    have hm : 0 < ((T : ℝ) + 1 - s) / 2 := by
      linarith [abs_lt.mp hsdom |>.2]
    have hT : 0 < (T : ℝ) + 1 := by positivity
    positivity
  have hbdd : ∀ (endowment w : ℝ), 0 < endowment →
      BddAbove ((fun s : ℝ => w * s - ktPotential T endowment s) ''
        ktReachableStateDomain T) := by
    intro endowment w hendowment
    refine ⟨|w| * (T : ℝ), ?_⟩
    rintro y ⟨s, hs, rfl⟩
    have hs' : |s| ≤ (T : ℝ) := hs
    calc
      w * s - ktPotential T endowment s ≤ w * s :=
        sub_le_self _ (hpotential_pos endowment hendowment s hs).le
      _ ≤ |w * s| := le_abs_self _
      _ = |w| * |s| := abs_mul _ _
      _ ≤ |w| * (T : ℝ) := mul_le_mul_of_nonneg_left hs' (abs_nonneg w)
  have hA_nonempty : A.Nonempty := by
    refine ⟨v * 0 - ktPotential T η 0, 0, ?_, rfl⟩
    simp [ktReachableStateDomain]
  have hB_nonempty : B.Nonempty := by
    refine ⟨(v / η) * 0 - ktPotential T 1 0, 0, ?_, rfl⟩
    simp [ktReachableStateDomain]
  have hA_bdd : BddAbove A := hbdd η v hη
  have hB_bdd : BddAbove B := hbdd 1 (v / η) one_pos
  unfold ktConjugate
  change sSup A = η * sSup B
  apply le_antisymm
  · apply csSup_le hA_nonempty
    intro a ha
    rcases ha with ⟨s, hs, rfl⟩
    change v * s - ktPotential T η s ≤ η * sSup B
    rw [hobjective]
    exact mul_le_mul_of_nonneg_left (le_csSup hB_bdd ⟨s, hs, rfl⟩) hη.le
  · have hsup : sSup B ≤ sSup A / η := by
      apply csSup_le hB_nonempty
      intro b hb
      rcases hb with ⟨s, hs, rfl⟩
      apply (le_div_iff₀ hη).2
      have ha := le_csSup hA_bdd ⟨s, hs, rfl⟩
      change v * s - ktPotential T η s ≤ sSup A at ha
      rw [hobjective] at ha
      simpa [mul_comm] using ha
    simpa [mul_comm] using (le_div_iff₀ hη).1 hsup

/-- Assign node `i` an endowment proportional to its local normalization
scale: `ε_i = ε λ_i / average(λ)`.

Paper proportional allocation in Section `sec:kt-analysis`.
-/
noncomputable def proportionalEndowment {Node : Type*} [Fintype Node]
    (ε : ℝ) (scale : Node → ℝ) (i : Node) : ℝ :=
  ε * scale i / average scale

private lemma average_pos_of_pos
    {Node : Type*} [Fintype Node] [Nonempty Node]
    {f : Node → ℝ} (hf : ∀ i, 0 < f i) :
    0 < average f := by
  unfold average
  exact div_pos (Finset.sum_pos (fun i _ => hf i) Finset.univ_nonempty)
    (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Node))

/-- Proportional endowments have prescribed network average `ε`.

Paper proportional allocation in Section `sec:kt-analysis`.
-/
lemma average_proportionalEndowment
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (ε : ℝ) (scale : Node → ℝ) (haverage : average scale ≠ 0) :
    average (proportionalEndowment ε scale) = ε := by
  have hcard : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Node ≠ 0)
  have havg' : (∑ i, scale i) / (nodeCount Node : ℝ) ≠ 0 := by
    simpa only [average] using haverage
  have hsum : (∑ i, scale i) ≠ 0 := by
    intro hzero
    apply havg'
    rw [hzero, zero_div]
  unfold proportionalEndowment average
  rw [show (∑ i, ε * scale i / ((∑ i, scale i) / (nodeCount Node : ℝ))) =
      ε / ((∑ i, scale i) / (nodeCount Node : ℝ)) * (∑ i, scale i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring]
  field_simp [hsum]

/-- Every node has the same scale-to-endowment ratio under proportional
allocation.

Paper proof of `cor:kt-network-regret`.
-/
lemma proportionalEndowment_scale_ratio
    {Node : Type*} [Fintype Node] [Nonempty Node]
    {ε : ℝ} (hε : 0 < ε) {scale : Node → ℝ}
    (hscale : ∀ i, 0 < scale i) (i : Node) :
    scale i / proportionalEndowment ε scale i = average scale / ε := by
  have havg := average_pos_of_pos hscale
  have hi : scale i ≠ 0 := (hscale i).ne'
  unfold proportionalEndowment
  field_simp [hε.ne', havg.ne', hi]

/-- Proportional endowment cancels local action scaling node by node.

The endowment scaling used in Section `sec:kt-analysis`.
-/
lemma proportionalEndowment_scaled_prediction
    {Node : Type*} [Fintype Node] [Nonempty Node]
    {ε : ℝ} (hε : 0 < ε) {scale : Node → ℝ}
    (hscale : ∀ i, 0 < scale i) (i : Node) (t : ℕ) (s : ℝ) :
    ktPrediction t (proportionalEndowment ε scale i) s / scale i =
      (ε / average scale) * ktPrediction t 1 s := by
  have havg := average_pos_of_pos hscale
  rw [ktPrediction_endowment_linear]
  unfold proportionalEndowment
  field_simp [(hscale i).ne', havg.ne']

/-- The node-average of explicit KT envelopes with proportional endowments.

Paper proof of `cor:kt-network-regret`.
-/
noncomputable def averageKTEnvelope {Node : Type*} [Fintype Node]
    (T : ℕ) (ε : ℝ) (scale : Node → ℝ) (comparator : ℝ) : ℝ :=
  average (fun i =>
    ktEnvelope T (proportionalEndowment ε scale i)
      (scale i * comparator))

/-- Under positive scales, proportional allocation turns the average of the
nodewise KT envelopes into one KT envelope at the average scale.

The proof uses `scale i / ε_i = average scale / ε`, pulls the common
logarithm out of the finite average, and applies
`average_proportionalEndowment` to the additive terms.

Paper proof of `cor:kt-network-regret`.
-/
lemma averageKTEnvelope_eq
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) {scale : Node → ℝ}
    (hscale : ∀ i, 0 < scale i) (comparator : ℝ) :
    averageKTEnvelope T ε scale comparator =
      ktEnvelope T ε (average scale * comparator) := by
  have hcard : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Node)
  have havg := average_pos_of_pos hscale
  have hsum : 0 < ∑ i, scale i :=
    Finset.sum_pos (fun i _ => hscale i) Finset.univ_nonempty
  have hpoint (i : Node) :
      ktEnvelope T (proportionalEndowment ε scale i) (scale i * comparator) =
        scale i / average scale * ktEnvelope T ε (average scale * comparator) := by
    unfold ktEnvelope proportionalEndowment
    rw [abs_mul, abs_of_pos (hscale i), abs_mul, abs_of_pos havg]
    field_simp [hε.ne', havg.ne', (hscale i).ne']
  unfold averageKTEnvelope
  change (∑ i, ktEnvelope T (proportionalEndowment ε scale i)
      (scale i * comparator)) / (nodeCount Node : ℝ) =
    ktEnvelope T ε (average scale * comparator)
  simp_rw [hpoint]
  rw [← Finset.sum_mul]
  rw [show (∑ i, scale i / average scale) = (nodeCount Node : ℝ) by
    rw [← Finset.sum_div]
    unfold average
    field_simp [havg.ne', hcard.ne']]
  field_simp [hcard.ne']

/-- Average form of the explicit conjugate estimate under proportional
endowments.

Apply `kt_conjugate_bound` at node `i` with comparator `scale i * u`; the
scale/endowment ratio makes the logarithm independent of `i`, and
`averageKTEnvelope_eq` performs the remaining average.

Paper proof of `cor:kt-network-regret`.
-/
lemma average_kt_envelope
    {Node : Type*} [Fintype Node] [Nonempty Node]
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) {scale : Node → ℝ}
    (hscale : ∀ i, 0 < scale i) (comparator : ℝ) :
    average (fun i =>
      proportionalEndowment ε scale i +
        ktConjugate T (proportionalEndowment ε scale i)
          (scale i * comparator)) ≤
      ktEnvelope T ε (average scale * comparator) := by
  have hcard : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Node)
  have hpositive : ∀ i, 0 < proportionalEndowment ε scale i := fun i => by
    unfold proportionalEndowment
    exact div_pos (mul_pos hε (hscale i)) (average_pos_of_pos hscale)
  calc
    average (fun i =>
        proportionalEndowment ε scale i +
          ktConjugate T (proportionalEndowment ε scale i)
            (scale i * comparator)) ≤
      average (fun i =>
        ktEnvelope T (proportionalEndowment ε scale i)
          (scale i * comparator)) := by
        unfold average
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ =>
            kt_conjugate_bound hT (hpositive i) (scale i * comparator)) hcard.le
    _ = averageKTEnvelope T ε scale comparator := rfl
    _ = ktEnvelope T ε (average scale * comparator) :=
      averageKTEnvelope_eq T hε hscale comparator

/-- The average local scale is positive on a nonempty network.

Paper average local scale in Section `sec:kt-analysis`.
-/
lemma averageLocalScale_pos
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (hgradientBound : 0 < gradientBound)
    (β : EdgeWeights Node) :
    0 < averageLocalScale gradientBound β :=
  average_pos_of_pos fun i => localScale_pos gradientBound hgradientBound β i

/-- Proportional allocation gives every node positive endowment when the
average endowment and all local scales are positive.

Paper proportional allocation in Section `sec:kt-analysis`.
-/
lemma proportionalEndowment_pos
    {Node : Type*} [Fintype Node] [Nonempty Node]
    {ε : ℝ} (hε : 0 < ε) {scale : Node → ℝ}
    (hscale : ∀ i, 0 < scale i) (i : Node) :
    0 < proportionalEndowment ε scale i := by
  unfold proportionalEndowment
  exact div_pos (mul_pos hε (hscale i)) (average_pos_of_pos hscale)

/-- The proportional-endowment KT instance of the local wrapper.

Each node runs KT on the correction's feedback with endowment `ε λ_i / λ̄`.
`IsKTTrace` ensures its action depends only on earlier feedback.
-/
def IsLocallyScaledKTTrace
    {Node : Type*} [Fintype Node] {T : ℕ} {game : OnlineLearningGame Node}
    (correction : EdgeCorrection game) (play : game.Play (Fin T)) (ε : ℝ) : Prop :=
  ∀ i, IsKTTrace (proportionalEndowment ε correction.scale i)
    (fun t => correction.action play t i) (fun t => correction.feedback play t i)

/-- The local wrapper using wealth-based KT with proportional endowments. -/
def IsLocallyScaledWealthKTTrace
    {Node : Type*} [Fintype Node] {T : ℕ} {game : OnlineLearningGame Node}
    (correction : EdgeCorrection game) (play : game.Play (Fin T)) (ε : ℝ) : Prop :=
  ∀ i, IsWealthKTTrace (proportionalEndowment ε correction.scale i)
    (fun t => correction.action play t i) (fun t => correction.feedback play t i)

/-- Paper Corollary `cor:kt-network-regret`: proportional endowments give
one KT envelope at the average local scale. -/
theorem locally_scaled_kt_network_regret
    {Node : Type*} [Fintype Node] [Nonempty Node] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play (Fin T)) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (htrace : IsLocallyScaledKTTrace correction play ε) (u : ℝ) :
    play.regret u ≤ ktEnvelope T ε (correction.averageScale * u) := by
  have hbase : correction.HasRegretBounds play (fun i v =>
      proportionalEndowment ε correction.scale i +
        ktConjugate T (proportionalEndowment ε correction.scale i) v) := by
    intro i
    convert kt_local_regret
      (proportionalEndowment_pos hε correction.scale_pos i)
      (fun t => correction.feedback play t i)
      (fun t => correction.feedback_bounded play t i) using 1
    exact funext (htrace i)
  exact (blackBoxNodewiseTransfer correction play hbase u).trans
    (average_kt_envelope hT hε correction.scale_pos u)

/-- The paper's KT network bound also holds for the wealth-based variant. -/
theorem locally_scaled_wealth_kt_network_regret
    {Node : Type*} [Fintype Node] [Nonempty Node] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play (Fin T)) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (htrace : IsLocallyScaledWealthKTTrace correction play ε) (u : ℝ) :
    play.regret u ≤ ktEnvelope T ε (correction.averageScale * u) := by
  have hbase : correction.HasRegretBounds play (fun i v =>
      proportionalEndowment ε correction.scale i +
        ktConjugate T (proportionalEndowment ε correction.scale i) v) := by
    intro i
    convert kt_wealth_local_regret
      (proportionalEndowment_pos hε correction.scale_pos i)
      (fun t => correction.feedback play t i)
      (fun t => correction.feedback_bounded play t i) using 1
    exact funext (htrace i)
  exact (blackBoxNodewiseTransfer correction play hbase u).trans
    (average_kt_envelope hT hε correction.scale_pos u)

/-- Corrected KT loses less than its average endowment against zero
at every positive horizon (paper `sec:kt-analysis`). -/
theorem locally_scaled_kt_zero_comparator_lt_endowment
    {Node : Type*} [Fintype Node] [Nonempty Node] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play (Fin T)) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (htrace : IsLocallyScaledKTTrace correction play ε) :
    play.regret 0 < ε := by
  have hbound := locally_scaled_kt_network_regret correction play hT hε htrace 0
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  norm_num [ktEnvelope] at hbound
  have hfactor :
      0 < (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.exp 1)⁻¹ := by
    positivity
  nlinarith [mul_pos hε hfactor]

end ComparatorAdaptiveNetworkRegret
