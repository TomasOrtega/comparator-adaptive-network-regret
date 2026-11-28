import ComparatorAdaptiveNetworkRegret.KT
import ComparatorAdaptiveNetworkRegret.Topology
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open scoped BigOperators InnerProductSpace ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace ComparatorAdaptiveNetworkRegret

noncomputable section

attribute [local instance] Classical.propDecidable

/-!
# Hilbert-space extension

This module states the extension in `paper/main.tex`, Section
`sec:extensions`. The scalar cut certificate is unchanged. Absolute values,
scalar products, and signs become norms, real inner products, and unit directions.
-/

/-- Complete ordered-pair disagreement for Hilbert-valued predictions.

Paper Section `sec:extensions`.
-/
def hilbertDisagreement
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    (prediction : Node → H) : ℝ :=
  (∑ i, ∑ j, ‖prediction i - prediction j‖) /
    ((nodeCount Node : ℝ) ^ 2)

/-- Weighted graph total variation for Hilbert-valued profiles. -/
def weightedHilbertTV
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    (β : EdgeWeights Node) (prediction : Node → H) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ i, ∑ j, β i j * ‖prediction i - prediction j‖

/-- A vector `g` is a supporting subgradient of a real-valued function on a
real Hilbert space at `x`. -/
def IsHilbertSubgradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (loss : H → ℝ) (g x : H) : Prop :=
  ∀ y : H, loss x + inner ℝ g (y - x) ≤ loss y

/-- Convex Hilbert-space loss with an everywhere-existing subgradient and a
global norm bound on every subgradient.

Paper Section `sec:extensions` explicitly assumes a subgradient at every point.
-/
def UniformlyBoundedHilbertSubgradients
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradientBound : ℝ) (loss : H → ℝ) : Prop :=
  ConvexOn ℝ Set.univ loss ∧
    (∀ x : H, ∃ g : H, IsHilbertSubgradientAt loss g x) ∧
    ∀ (x g : H), IsHilbertSubgradientAt loss g x → ‖g‖ ≤ gradientBound

/-- Hilbert-valued one-round network regret. -/
def hilbertNetworkRoundRegret
    {Node H : Type*} [Fintype Node]
    (loss : Node → H → ℝ) (prediction : Node → H)
    (comparator : H) : ℝ :=
  (∑ i, ∑ j, (loss j (prediction i) - loss j comparator)) /
    ((nodeCount Node : ℝ) ^ 2)

/-- Hilbert-valued cumulative network regret over a finite realized trace. -/
def hilbertNetworkRegret
    {Node Time H : Type*} [Fintype Node] [Fintype Time]
    (loss : Time → Node → H → ℝ) (prediction : Time → Node → H)
    (comparator : H) : ℝ :=
  ∑ t, hilbertNetworkRoundRegret (loss t) (prediction t) comparator

/-- A play of the same network game with Hilbert-space decisions and oracles. -/
structure OnlineLearningGame.HilbertPlay {Node : Type*} (game : OnlineLearningGame Node)
    (Time H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Vector decisions revealed before each round's losses are selected. -/
  prediction : Time → Node → H
  /-- Local losses cross-evaluated by network regret. -/
  loss : Time → Node → H → ℝ
  /-- The locally observed supporting vector at each node. -/
  subgradient : Time → Node → H
  /-- Global norm control, with supporting vectors existing everywhere. -/
  loss_valid : ∀ t i, UniformlyBoundedHilbertSubgradients game.gradientBound (loss t i)
  /-- Supporting vectors are valid at the corresponding played decisions. -/
  oracle_valid : ∀ t i, IsHilbertSubgradientAt (loss t i) (subgradient t i) (prediction t i)

namespace OnlineLearningGame.HilbertPlay

variable {Node Time H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {game : OnlineLearningGame Node}

def roundRegret [Fintype Node] (play : game.HilbertPlay Time H) (t : Time) (u : H) : ℝ :=
  hilbertNetworkRoundRegret (play.loss t) (play.prediction t) u

def regret [Fintype Node] [Fintype Time] (play : game.HilbertPlay Time H) (u : H) : ℝ :=
  hilbertNetworkRegret play.loss play.prediction u

theorem subgradient_bound (play : game.HilbertPlay Time H) (t : Time) (i : Node) :
    ‖play.subgradient t i‖ ≤ game.gradientBound :=
  (play.loss_valid t i).2.2 _ _ (play.oracle_valid t i)

end OnlineLearningGame.HilbertPlay

/-- Unit vector in the direction of `v`, with value zero at `v = 0`.

Paper Section `sec:extensions`.
-/
noncomputable def edgeUnit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) : H :=
  if v = 0 then 0 else ‖v‖⁻¹ • v

/-- The edge direction is always in the closed unit ball. -/
theorem norm_edgeUnit_le_one
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) :
    ‖edgeUnit v‖ ≤ 1 := by
  by_cases hv : v = 0 <;> simp [edgeUnit, hv, norm_smul]

/-- Reversing an edge negates its unit direction. -/
theorem edgeUnit_neg
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) :
    edgeUnit (-v) = -edgeUnit v := by
  by_cases hv : v = 0 <;> simp [edgeUnit, hv, neg_eq_zero, smul_neg]

/-- Pairing an edge direction with its difference recovers the norm. -/
theorem inner_edgeUnit_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) :
    inner ℝ (edgeUnit v) v = ‖v‖ := by
  by_cases hv : v = 0 <;> simp [edgeUnit, hv, inner_smul_left, pow_two]

/-- Hilbert-valued KT state after the first `t` feedback vectors. -/
def hilbertKTState
    {H : Type*} [NormedAddCommGroup H]
    (feedback : ℕ → H) (t : ℕ) : H :=
  -(∑ k ∈ Finset.range t, feedback k)

/-- Radial KT prediction: use the scalar KT magnitude in the direction of the
current Hilbert-space state, and return zero at the origin.

This is the potential-based radial variant; the paper also uses scalar wealth.
-/
noncomputable def radialKTPrediction
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t : ℕ) (endowment : ℝ) (state : H) : H :=
  ktPrediction t endowment ‖state‖ • edgeUnit state

/-- Zero-based radial KT action trace. -/
noncomputable def radialKTAction
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (endowment : ℝ) (feedback : ℕ → H) (t : ℕ) : H :=
  radialKTPrediction (t + 1) endowment (hilbertKTState feedback t)

/-- Extend a finite Hilbert-valued feedback trace by zero. -/
def extendFinHilbertFeedback
    {T : ℕ} {H : Type*} [Zero H] (feedback : Fin T → H) : ℕ → H :=
  fun t => if ht : t < T then feedback ⟨t, ht⟩ else 0

/-- A finite action/feedback pair follows the radial KT recursion. -/
def IsRadialKTTrace
    {T : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (endowment : ℝ) (action feedback : Fin T → H) : Prop :=
  ∀ t, action t =
    radialKTAction endowment (extendFinHilbertFeedback feedback) t.val

/-- Scalar wealth for radial KT with vector feedback. -/
noncomputable def radialKTWealth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (endowment : ℝ) (feedback : ℕ → H) : ℕ → ℝ
  | 0 => endowment
  | t + 1 => radialKTWealth endowment feedback t *
      (1 - inner ℝ (feedback t) (hilbertKTState feedback t) / ((t : ℝ) + 1))

/-- Wealth-based radial KT action at paper round `t + 1`. -/
noncomputable def radialKTWealthAction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (endowment : ℝ) (feedback : ℕ → H) (t : ℕ) : H :=
  (radialKTWealth endowment feedback t / ((t : ℝ) + 1)) •
    hilbertKTState feedback t

lemma radialKTWealth_succ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (endowment : ℝ) (feedback : ℕ → H) (t : ℕ) :
    radialKTWealth endowment feedback (t + 1) =
      radialKTWealth endowment feedback t -
        inner ℝ (feedback t) (radialKTWealthAction endowment feedback t) := by
  simp only [radialKTWealth, radialKTWealthAction, inner_smul_right]
  ring

/-- A finite trace follows wealth-based radial KT. -/
def IsRadialWealthKTTrace
    {T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (endowment : ℝ) (action feedback : Fin T → H) : Prop :=
  ∀ t, action t =
    radialKTWealthAction endowment (extendFinHilbertFeedback feedback) t.val

/-- Hilbert-space edge correction in orientation-free matrix form.

Paper Section `sec:extensions`.
-/
noncomputable def hilbertCorrection
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → H) (i : Node) : H :=
  (gradientBound * (nodeCount Node : ℝ)) •
    ∑ j, β i j • edgeUnit (prediction i - prediction j)

/-- A base action scaled by the same scalar local normalization as in the
one-dimensional wrapper. -/
def playedHilbertAction
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (action : Node → H) (i : Node) : H :=
  (localScale gradientBound β i)⁻¹ • action i

/-- The normalized Hilbert-space augmented feedback. -/
noncomputable def normalizedHilbertFeedback
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction subgradient : Node → H) (i : Node) : H :=
  (localScale gradientBound β i)⁻¹ •
    (subgradient i + hilbertCorrection gradientBound β prediction i)

/-- A realized inner-product regret certificate for a Hilbert-valued base
learner. -/
def RealizedHilbertRegretBound
    {Time H : Type*} [Fintype Time]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (action feedback : Time → H) (bound : H → ℝ) : Prop :=
  ∀ comparator : H,
    ∑ t, inner ℝ (feedback t) (action t - comparator) ≤ bound comparator

namespace EdgeCorrection

variable {Node Time H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {game : OnlineLearningGame Node}

def hilbertAction (correction : EdgeCorrection game) (play : game.HilbertPlay Time H)
    (t : Time) (i : Node) : H :=
  correction.scale i • play.prediction t i

def hilbertFeedback (correction : EdgeCorrection game) (play : game.HilbertPlay Time H)
    (t : Time) : Node → H :=
  normalizedHilbertFeedback game.gradientBound correction.weights
    (play.prediction t) (play.subgradient t)

def HasHilbertRegretBounds [Fintype Time] (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) (bound : Node → H → ℝ) : Prop :=
  ∀ i, RealizedHilbertRegretBound (fun t => correction.hilbertAction play t i)
    (fun t => correction.hilbertFeedback play t i) (bound i)

end EdgeCorrection

private lemma logBarrier_convexOn {R d : ℝ} (hR : R < d) (hd : 0 < d) :
    ConvexOn ℝ (Set.Icc 0 R) (fun q => -Real.log (1 - q / d)) := by
  have harg (q : ℝ) (hq : q ∈ Set.Icc 0 R) : 0 < 1 - q / d := by
    apply sub_pos.mpr
    exact (div_lt_one hd).2 (hq.2.trans_lt hR)
  have hcont : ContinuousOn (fun q : ℝ => -Real.log (1 - q / d))
      (Set.Icc 0 R) := by
    intro q hq
    have hc : ContinuousAt (fun q : ℝ => 1 - q / d) q := by fun_prop
    have hlog : ContinuousAt
        (Real.log ∘ (fun q : ℝ => 1 - q / d)) q :=
      ContinuousAt.comp (f := fun q : ℝ => 1 - q / d)
        (Real.continuousAt_log (harg q hq).ne') hc
    have hneg : ContinuousWithinAt
        ((-Real.log) ∘ (fun q : ℝ => 1 - q / d)) (Set.Icc 0 R) q :=
      hlog.neg.continuousWithinAt
    have heq : (-Real.log) ∘ (fun q : ℝ => 1 - q / d) =
        (fun q : ℝ => -Real.log (1 - q / d)) := by
      funext y
      rfl
    rw [heq] at hneg
    exact hneg
  have hfirst (q : ℝ) (hq : q ∈ interior (Set.Icc 0 R)) :
      HasDerivWithinAt (fun q : ℝ => -Real.log (1 - q / d))
        (1 / (d - q)) (interior (Set.Icc 0 R)) q := by
    have hq' : q ∈ Set.Icc 0 R := interior_subset hq
    have hinner := (hasDerivAt_const q 1).sub ((hasDerivAt_id q).div_const d)
    have hlog := (Real.hasDerivAt_log (harg q hq').ne').comp q hinner
    exact (hlog.neg.congr_deriv (by
      field_simp [hd.ne']
      ring)).hasDerivWithinAt
  have hsecond (q : ℝ) (hq : q ∈ interior (Set.Icc 0 R)) :
      HasDerivWithinAt (fun q : ℝ => 1 / (d - q))
        (1 / (d - q) ^ 2) (interior (Set.Icc 0 R)) q := by
    have hq' : q ∈ Set.Icc 0 R := interior_subset hq
    have hden : d - q ≠ 0 := by linarith [hR, hq'.2]
    have hinner := (hasDerivAt_const q d).sub (hasDerivAt_id q)
    have hquot := (hasDerivAt_const q 1).div hinner hden
    refine (hquot.congr_deriv ?_).hasDerivWithinAt
    show (0 * (d - q) - 1 * (0 - 1)) / (d - q) ^ 2 =
      1 / (d - q) ^ 2
    ring
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 R) hcont
    hfirst hsecond (fun q hq => by positivity)

/-- The KT potential is convex as a function of squared nonnegative radius.

This is the central analytic fact behind radial KT.  Its domain is exactly the
squared reachable interval, so every Gamma argument stays positive.
-/
theorem ktPotential_sqrt_convexOn
    {t : ℕ} (ht : 1 ≤ t) {endowment : ℝ} (hendowment : 0 < endowment) :
    ConvexOn ℝ (Set.Icc 0 ((t : ℝ) ^ 2))
      (fun squaredRadius =>
        ktPotential t endowment (Real.sqrt squaredRadius)) := by
  let D : Set ℝ := Set.Icc 0 ((t : ℝ) ^ 2)
  let a : ℝ := ((t : ℝ) + 1) / 2
  let L : ℕ → ℝ → ℝ := fun n q =>
    Real.BohrMollerup.logGammaSeq (a + Real.sqrt q / 2) n +
      Real.BohrMollerup.logGammaSeq (a - Real.sqrt q / 2) n -
        2 * Real.BohrMollerup.logGammaSeq a n
  let A : ℕ → ℝ → ℝ := fun n q =>
    ktPotential t endowment 0 * Real.exp (L n q)
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsqrt_le (q : ℝ) (hq : q ∈ D) : Real.sqrt q ≤ (t : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨htR.le, hq.2⟩
  have hx (q : ℝ) (hq : q ∈ D) : |Real.sqrt q / 2| < a := by
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt q / 2)]
    dsimp [a]
    linarith [hsqrt_le q hq]
  have hidentity (n : ℕ) (q : ℝ) (hq : q ∈ D) :
      L n q = ∑ m ∈ Finset.range (n + 1),
        -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2)) := by
    have hqnonneg : 0 ≤ q := hq.1
    have hsqrtSq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hqnonneg
    have hterm (m : ℕ) :
        2 * Real.log (a + (m : ℝ)) -
            Real.log (a + Real.sqrt q / 2 + (m : ℝ)) -
            Real.log (a - Real.sqrt q / 2 + (m : ℝ)) =
          -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2)) := by
      let u : ℝ := a + (m : ℝ)
      let x : ℝ := Real.sqrt q / 2
      have hu : 0 < u := by dsimp [u]; positivity
      have hxu : |x| < u := by
        apply lt_of_lt_of_le (hx q hq)
        dsimp [u]
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hup : 0 < u + x := by linarith [abs_lt.mp hxu |>.1]
      have hum : 0 < u - x := by linarith [abs_lt.mp hxu |>.2]
      rw [show 1 - q / (4 * u ^ 2) = (u + x) * (u - x) / u ^ 2 by
        dsimp [x]
        field_simp [hu.ne']
        nlinarith]
      rw [Real.log_div (mul_ne_zero hup.ne' hum.ne') (pow_ne_zero 2 hu.ne'),
        Real.log_mul hup.ne' hum.ne', Real.log_pow]
      dsimp [u, x]
      ring_nf
    have hseq : L n q = (∑ m ∈ Finset.range (n + 1),
        (2 * Real.log (a + (m : ℝ)) -
          Real.log (a + Real.sqrt q / 2 + (m : ℝ)) -
          Real.log (a - Real.sqrt q / 2 + (m : ℝ)))) := by
      dsimp [L, Real.BohrMollerup.logGammaSeq]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hseq]
    apply Finset.sum_congr rfl
    intro m hm
    exact hterm m
  have hlimit (q : ℝ) (hq : q ∈ D) :
      Tendsto (fun n : ℕ => A n q) atTop
        (nhds (ktPotential t endowment (Real.sqrt q))) := by
    have hplusArg : 0 < a + Real.sqrt q / 2 := by
      linarith [abs_lt.mp (hx q hq) |>.1]
    have hminusArg : 0 < a - Real.sqrt q / 2 := by
      linarith [abs_lt.mp (hx q hq) |>.2]
    have hgammaPlus : 0 < Real.Gamma (a + Real.sqrt q / 2) :=
      Real.Gamma_pos_of_pos hplusArg
    have hgammaMinus : 0 < Real.Gamma (a - Real.sqrt q / 2) :=
      Real.Gamma_pos_of_pos hminusArg
    have hgamma0 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hL : Tendsto (fun n : ℕ => L n q) atTop
        (nhds (Real.log (Real.Gamma (a + Real.sqrt q / 2)) +
          Real.log (Real.Gamma (a - Real.sqrt q / 2)) -
            2 * Real.log (Real.Gamma a))) := by
      dsimp [L]
      exact ((Real.BohrMollerup.tendsto_log_gamma hplusArg).add
        (Real.BohrMollerup.tendsto_log_gamma hminusArg)).sub
          ((Real.BohrMollerup.tendsto_log_gamma ha).const_mul 2)
    have hvalue : ktPotential t endowment 0 *
        Real.exp (Real.log (Real.Gamma (a + Real.sqrt q / 2)) +
          Real.log (Real.Gamma (a - Real.sqrt q / 2)) -
            2 * Real.log (Real.Gamma a)) =
          ktPotential t endowment (Real.sqrt q) := by
      rw [show 2 * Real.log (Real.Gamma a) =
          Real.log (Real.Gamma a) + Real.log (Real.Gamma a) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_add,
        Real.exp_log hgammaPlus, Real.exp_log hgammaMinus,
        Real.exp_log hgamma0]
      have hA0p : (((t : ℝ) + 1 + 0) / 2) = a := by dsimp [a]; ring
      have hA0m : (((t : ℝ) + 1 - 0) / 2) = a := by dsimp [a]; ring
      have hAp : (((t : ℝ) + 1 + Real.sqrt q) / 2) =
          a + Real.sqrt q / 2 := by dsimp [a]; ring
      have hAm : (((t : ℝ) + 1 - Real.sqrt q) / 2) =
          a - Real.sqrt q / 2 := by dsimp [a]; ring
      rw [ktPotential, ktPotential, hA0p, hA0m, hAp, hAm]
      field_simp [hgamma0.ne']
    rw [← hvalue]
    dsimp [A]
    exact ((Real.continuous_exp.tendsto _).comp hL).const_mul
      (ktPotential t endowment 0)
  change ConvexOn ℝ D (fun q => ktPotential t endowment (Real.sqrt q))
  refine ⟨by simpa [D] using convex_Icc (0 : ℝ) ((t : ℝ) ^ 2), ?_⟩
  intro q hq q' hq' r s hr hs hrs
  have hq_literal : q ∈ Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) := by
    simpa [D] using hq
  have hq'_literal : q' ∈ Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) := by
    simpa [D] using hq'
  have hcombo_literal : r • q + s • q' ∈
      Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) :=
    (convex_Icc (0 : ℝ) ((t : ℝ) ^ 2))
      hq_literal hq'_literal hr hs hrs
  have hcombo : r • q + s • q' ∈ D := by
    simpa [D] using hcombo_literal
  have hdenom (m : ℕ) :
      (t : ℝ) ^ 2 < 4 * (a + (m : ℝ)) ^ 2 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hright : 0 ≤ 2 * (a + (m : ℝ)) := by positivity
    have hlinear : (t : ℝ) < 2 * (a + (m : ℝ)) := by
      dsimp [a]
      linarith
    have hsquares := (sq_lt_sq₀ htR.le hright).2 hlinear
    nlinarith
  have hdenom_pos (m : ℕ) : 0 < 4 * (a + (m : ℝ)) ^ 2 := by
    positivity
  have hfinite (n : ℕ) :
      A n (r • q + s • q') ≤ r • A n q + s • A n q' := by
    have hsum :
        (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - (r • q + s • q') /
              (4 * (a + (m : ℝ)) ^ 2))) ≤
          r • (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2))) +
          s • (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - q' / (4 * (a + (m : ℝ)) ^ 2))) := by
      calc
        (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - (r • q + s • q') /
              (4 * (a + (m : ℝ)) ^ 2))) ≤
            ∑ m ∈ Finset.range (n + 1),
              (r • (-Real.log (1 - q /
                (4 * (a + (m : ℝ)) ^ 2))) +
               s • (-Real.log (1 - q' /
                (4 * (a + (m : ℝ)) ^ 2)))) := by
          apply Finset.sum_le_sum
          intro m hm
          exact (logBarrier_convexOn (hdenom m) (hdenom_pos m)).2
            hq_literal hq'_literal hr hs hrs
        _ = r • (∑ m ∈ Finset.range (n + 1),
              -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2))) +
            s • (∑ m ∈ Finset.range (n + 1),
              -Real.log (1 - q' / (4 * (a + (m : ℝ)) ^ 2))) := by
          simp only [Finset.sum_add_distrib, Finset.smul_sum]
    have hexp :
        Real.exp (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - (r • q + s • q') /
              (4 * (a + (m : ℝ)) ^ 2))) ≤
          r • Real.exp (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2))) +
          s • Real.exp (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - q' / (4 * (a + (m : ℝ)) ^ 2))) := by
      calc
        Real.exp (∑ m ∈ Finset.range (n + 1),
            -Real.log (1 - (r • q + s • q') /
              (4 * (a + (m : ℝ)) ^ 2))) ≤
            Real.exp
              (r • (∑ m ∈ Finset.range (n + 1),
                -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2))) +
               s • (∑ m ∈ Finset.range (n + 1),
                -Real.log (1 - q' / (4 * (a + (m : ℝ)) ^ 2)))) :=
          Real.exp_le_exp.mpr hsum
        _ ≤ r • Real.exp (∑ m ∈ Finset.range (n + 1),
              -Real.log (1 - q / (4 * (a + (m : ℝ)) ^ 2))) +
            s • Real.exp (∑ m ∈ Finset.range (n + 1),
              -Real.log (1 - q' / (4 * (a + (m : ℝ)) ^ 2))) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
    have hF0 : 0 ≤ ktPotential t endowment 0 := by
      have hgamma : 0 < Real.Gamma (((t : ℝ) + 1) / 2) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hgammaT : 0 < Real.Gamma ((t : ℝ) + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      unfold ktPotential
      norm_num
      positivity
    dsimp [A]
    rw [hidentity n (r * q + s * q') (by
        simpa only [smul_eq_mul] using hcombo),
      hidentity n q hq, hidentity n q' hq']
    have hmul := mul_le_mul_of_nonneg_left hexp hF0
    exact hmul.trans_eq (by ring)
  refine le_of_tendsto_of_tendsto (hlimit _ hcombo) ?_
    (Filter.Eventually.of_forall hfinite)
  simpa only [smul_eq_mul] using
    ((hlimit q hq).const_mul r).add ((hlimit q' hq').const_mul s)

/-- Scalar analytic kernel behind the radial KT one-step inequality.

Here `radius` is the current state norm, `projection` is the feedback
component in the state direction, and `feedbackNorm` is the feedback norm.
The condition `|projection| ≤ feedbackNorm` is exactly Cauchy--Schwarz.
-/
theorem kt_radial_one_step_kernel
    {t : ℕ} (ht : 1 ≤ t) {endowment : ℝ} (hendowment : 0 < endowment)
    (radius projection feedbackNorm : ℝ)
    (hradius_nonnegative : 0 ≤ radius)
    (hradius : radius ≤ (t : ℝ) - 1)
    (hfeedbackNorm_nonnegative : 0 ≤ feedbackNorm)
    (hfeedbackNorm : feedbackNorm ≤ 1)
    (hprojection : |projection| ≤ feedbackNorm) :
    ktPotential (t - 1) endowment radius -
        projection * ktPrediction t endowment radius ≥
      ktPotential t endowment
        (Real.sqrt
          (radius ^ 2 - 2 * radius * projection + feedbackNorm ^ 2)) := by
  let q : ℝ := radius ^ 2 - 2 * radius * projection + feedbackNorm ^ 2
  let Q : ℝ := radius ^ 2 - 2 * radius * projection + 1
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hprojection_one : |projection| ≤ 1 := hprojection.trans hfeedbackNorm
  have hprojection_bounds := abs_le.mp hprojection_one
  have hprojectionSq : projection ^ 2 ≤ feedbackNorm ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg hfeedbackNorm_nonnegative] using hprojection
  have hfeedbackSq : feedbackNorm ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ hfeedbackNorm_nonnegative zero_le_one).2 hfeedbackNorm
  have hq_nonnegative : 0 ≤ q := by
    dsimp [q]
    nlinarith [sq_nonneg (radius - projection)]
  have hqQ : q ≤ Q := by
    dsimp [q, Q]
    nlinarith
  have hQ_nonnegative : 0 ≤ Q := hq_nonnegative.trans hqQ
  let leftWeight : ℝ := (1 - projection) / 2
  let rightWeight : ℝ := (1 + projection) / 2
  have hleft : 0 ≤ leftWeight := by dsimp [leftWeight]; linarith
  have hright : 0 ≤ rightWeight := by dsimp [rightWeight]; linarith
  have hweights : leftWeight + rightWeight = (1 : ℝ) := by
    dsimp [leftWeight, rightWeight]
    ring
  have hQcombo :
      leftWeight • (radius + 1) ^ 2 + rightWeight • (radius - 1) ^ 2 = Q := by
    dsimp [leftWeight, rightWeight, Q]
    ring
  have hplus_nonnegative : 0 ≤ radius + 1 := by linarith
  have hplus_le : radius + 1 ≤ (t : ℝ) := by linarith
  have hplusSq : (radius + 1) ^ 2 ≤ (t : ℝ) ^ 2 :=
    (sq_le_sq₀ hplus_nonnegative htR.le).2 hplus_le
  have hminus_abs : |radius - 1| ≤ (t : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hminusSq : (radius - 1) ^ 2 ≤ (t : ℝ) ^ 2 := by
    rw [sq_le_sq]
    simpa [abs_of_nonneg htR.le] using hminus_abs
  have hQ_le : Q ≤ (t : ℝ) ^ 2 := by
    rw [← hQcombo]
    calc
      leftWeight • (radius + 1) ^ 2 + rightWeight • (radius - 1) ^ 2 ≤
          leftWeight • (t : ℝ) ^ 2 + rightWeight • (t : ℝ) ^ 2 :=
        add_le_add (smul_le_smul_of_nonneg_left hplusSq hleft)
          (smul_le_smul_of_nonneg_left hminusSq hright)
      _ = (t : ℝ) ^ 2 := by
        simp only [smul_eq_mul]
        rw [← add_mul, hweights, one_mul]
  have hq_mem : q ∈ Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) :=
    ⟨hq_nonnegative, hqQ.trans hQ_le⟩
  have hQ_mem : Q ∈ Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) :=
    ⟨hQ_nonnegative, hQ_le⟩
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((t : ℝ) ^ 2) := by
    exact ⟨le_rfl, sq_nonneg _⟩
  have heven (x : ℝ) : ktPotential t endowment (-x) = ktPotential t endowment x := by
    rw [ktPotential, ktPotential]
    congr 2
    ring_nf
  have hminimum : ktPotential t endowment 0 ≤
      ktPotential t endowment (Real.sqrt Q) := by
    have hsqrt_nonnegative : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
    have hsqrt_le : Real.sqrt Q ≤ (t : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨htR.le, hQ_le⟩
    have hplusDomain : Real.sqrt Q ∈ ktPotentialDomain t := by
      change |Real.sqrt Q| < (t : ℝ) + 1
      rw [abs_of_nonneg hsqrt_nonnegative]
      linarith
    have hminusDomain : -Real.sqrt Q ∈ ktPotentialDomain t := by
      simpa only [ktPotentialDomain, Set.mem_ofPred_eq, abs_neg] using hplusDomain
    have hconv := (ktPotential_convexOn t hendowment).2
      hplusDomain hminusDomain (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • Real.sqrt Q +
        (1 / 2 : ℝ) • (-Real.sqrt Q) = 0 := by
      simp only [smul_eq_mul]
      ring
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    rw [heven] at hconv
    linarith
  have hmonotone : ktPotential t endowment (Real.sqrt q) ≤
      ktPotential t endowment (Real.sqrt Q) := by
    by_cases hQzero : Q = 0
    · have hqzero : q = 0 := by linarith
      rw [hqzero, hQzero]
    · have hQpos : 0 < Q := lt_of_le_of_ne hQ_nonnegative (Ne.symm hQzero)
      let c : ℝ := q / Q
      let d : ℝ := 1 - c
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have hc_le : c ≤ 1 := by
        dsimp [c]
        exact (div_le_one hQpos).2 hqQ
      have hd : 0 ≤ d := by dsimp [d]; linarith
      have hcd : c + d = (1 : ℝ) := by dsimp [d]; ring
      have hcomb : c • Q + d • (0 : ℝ) = q := by
        dsimp [c, d]
        simp only [mul_zero, add_zero]
        field_simp [hQzero]
      have hconv := (ktPotential_sqrt_convexOn ht hendowment).2
        hQ_mem hzero_mem hc hd hcd
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      calc
        ktPotential t endowment (Real.sqrt q) ≤
            c * ktPotential t endowment (Real.sqrt Q) +
              d * ktPotential t endowment (Real.sqrt 0) := hconv
        _ = c * ktPotential t endowment (Real.sqrt Q) +
              d * ktPotential t endowment 0 := by norm_num
        _ ≤ c * ktPotential t endowment (Real.sqrt Q) +
              d * ktPotential t endowment (Real.sqrt Q) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hminimum hd)
        _ = ktPotential t endowment (Real.sqrt Q) := by
          rw [← add_mul, hcd, one_mul]
  have hs : radius ∈ ktPredictionDomain t := by
    change |radius| ≤ (t : ℝ) - 1
    rwa [abs_of_nonneg hradius_nonnegative]
  have hplusPotential :
      ktPotential t endowment (Real.sqrt ((radius + 1) ^ 2)) =
        ktPotential t endowment (radius + 1) := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hplus_nonnegative]
  have hminusPotential :
      ktPotential t endowment (Real.sqrt ((radius - 1) ^ 2)) =
        ktPotential t endowment (radius - 1) := by
    rw [Real.sqrt_sq_eq_abs]
    by_cases hminus : 0 ≤ radius - 1
    · rw [abs_of_nonneg hminus]
    · rw [abs_of_nonpos (le_of_not_ge hminus), heven]
  have hendpoint : ktPotential t endowment (Real.sqrt Q) ≤
      leftWeight • ktPotential t endowment (radius + 1) +
        rightWeight • ktPotential t endowment (radius - 1) := by
    have hconv := (ktPotential_sqrt_convexOn ht hendowment).2
      ⟨sq_nonneg _, hplusSq⟩ ⟨sq_nonneg _, hminusSq⟩
        hleft hright hweights
    rw [hQcombo] at hconv
    change ktPotential t endowment (Real.sqrt Q) ≤
      leftWeight • ktPotential t endowment (Real.sqrt ((radius + 1) ^ 2)) +
        rightWeight • ktPotential t endowment (Real.sqrt ((radius - 1) ^ 2)) at hconv
    rwa [hplusPotential, hminusPotential] at hconv
  calc
    ktPotential t endowment (Real.sqrt q) ≤
        ktPotential t endowment (Real.sqrt Q) := hmonotone
    _ ≤ leftWeight • ktPotential t endowment (radius + 1) +
        rightWeight • ktPotential t endowment (radius - 1) := hendpoint
    _ = ktPotential (t - 1) endowment radius -
        projection * ktPrediction t endowment radius := by
      rw [ktPotential_eq_half_sum ht hendowment hs,
        ktPrediction_eq_half_difference ht hendowment hs]
      dsimp [leftWeight, rightWeight]
      ring

/-- One-step radial KT potential inequality for unit-ball feedback.

The state hypothesis is the radial version of `ktPredictionDomain`.  This
lemma isolates the only genuinely vector-valued analytic step needed by the
radial KT regret certificate.
-/
theorem radialKT_one_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t : ℕ} (ht : 1 ≤ t) {endowment : ℝ} (hendowment : 0 < endowment)
    (state feedback : H)
    (hstate : ‖state‖ ≤ (t : ℝ) - 1)
    (hfeedback : ‖feedback‖ ≤ 1) :
    ktPotential (t - 1) endowment ‖state‖ -
        inner ℝ feedback (radialKTPrediction t endowment state) ≥
      ktPotential t endowment ‖state - feedback‖ := by
  let projection : ℝ := inner ℝ feedback (edgeUnit state)
  have hprojection : |projection| ≤ ‖feedback‖ := by
    calc
      |projection| ≤ ‖feedback‖ * ‖edgeUnit state‖ :=
        abs_real_inner_le_norm feedback (edgeUnit state)
      _ ≤ ‖feedback‖ * 1 := mul_le_mul_of_nonneg_left
        (norm_edgeUnit_le_one state) (norm_nonneg feedback)
      _ = ‖feedback‖ := mul_one _
  have hkernel := kt_radial_one_step_kernel ht hendowment
    ‖state‖ projection ‖feedback‖ (norm_nonneg state) hstate
      (norm_nonneg feedback) hfeedback hprojection
  have hnormSq : ‖state - feedback‖ ^ 2 =
      ‖state‖ ^ 2 - 2 * ‖state‖ * projection + ‖feedback‖ ^ 2 := by
    by_cases hstateZero : state = 0
    · subst state
      simp [projection, edgeUnit]
    · have hnorm : ‖state‖ ≠ 0 := norm_ne_zero_iff.mpr hstateZero
      have hproj : ‖state‖ * projection = inner ℝ feedback state := by
        dsimp [projection]
        rw [edgeUnit, ite_eq_right hstateZero, inner_smul_right]
        field_simp
      rw [norm_sub_sq_real]
      rw [← real_inner_comm state feedback, ← hproj]
      ring
  rw [← hnormSq, Real.sqrt_sq (norm_nonneg _)] at hkernel
  convert hkernel using 1
  unfold radialKTPrediction
  rw [inner_smul_right]
  dsimp [projection]
  ring

private lemma norm_hilbertKTState_le
    {H : Type*} [NormedAddCommGroup H] (feedback : ℕ → H) (T : ℕ)
    (hfeedback : ∀ t < T, ‖feedback t‖ ≤ 1) :
    ‖hilbertKTState feedback T‖ ≤ (T : ℝ) := by
  unfold hilbertKTState
  rw [norm_neg]
  calc
    ‖∑ k ∈ Finset.range T, feedback k‖ ≤
        ∑ k ∈ Finset.range T, ‖feedback k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range T, (1 : ℝ) :=
      Finset.sum_le_sum fun k hk => hfeedback k (Finset.mem_range.mp hk)
    _ = T := by simp

lemma radialKTPrediction_eq_smul
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t : ℕ) (endowment : ℝ) (state : H) :
    radialKTPrediction t endowment state =
      (ktPotential (t - 1) endowment ‖state‖ / (t : ℝ)) • state := by
  by_cases hstate : state = 0
  · simp [hstate, radialKTPrediction, edgeUnit]
  · unfold radialKTPrediction ktPrediction edgeUnit
    rw [ite_eq_right hstate, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hstate]

/-- Wealth-based radial KT dominates the same potential as the potential variant. -/
theorem radialKTWealth_potential_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ) {endowment : ℝ} (hendowment : 0 < endowment)
    (feedback : ℕ → H) (hfeedback : ∀ t < T, ‖feedback t‖ ≤ 1) :
    ktPotential T endowment ‖hilbertKTState feedback T‖ ≤
      radialKTWealth endowment feedback T := by
  induction T with
  | zero => simp [radialKTWealth, hilbertKTState, ktPotential_zero_zero]
  | succ T ih =>
      have hprevious : ∀ t < T, ‖feedback t‖ ≤ 1 :=
        fun t ht => hfeedback t (Nat.lt_succ_of_lt ht)
      have hstate := norm_hilbertKTState_le feedback T hprevious
      have hinner : inner ℝ (feedback T) (hilbertKTState feedback T) ≤ (T : ℝ) := by
        calc
          inner ℝ (feedback T) (hilbertKTState feedback T) ≤
              ‖feedback T‖ * ‖hilbertKTState feedback T‖ := real_inner_le_norm _ _
          _ ≤ 1 * (T : ℝ) :=
            mul_le_mul (hfeedback T (Nat.lt_succ_self T)) hstate
              (norm_nonneg _) (by norm_num)
          _ = T := one_mul _
      have hfactor : 0 ≤
          1 - inner ℝ (feedback T) (hilbertKTState feedback T) / ((T : ℝ) + 1) := by
        have hden : 0 < (T : ℝ) + 1 := by positivity
        have := (div_le_one hden).2 (by linarith :
          inner ℝ (feedback T) (hilbertKTState feedback T) ≤ (T : ℝ) + 1)
        linarith
      have hstep := radialKT_one_step (Nat.succ_pos T) hendowment
        (hilbertKTState feedback T) (feedback T) (by norm_num; exact hstate)
        (hfeedback T (Nat.lt_succ_self T))
      rw [radialKTPrediction_eq_smul, inner_smul_right] at hstep
      simp only [Nat.succ_sub_one, Nat.cast_succ] at hstep
      have hstateSucc : hilbertKTState feedback (T + 1) =
          hilbertKTState feedback T - feedback T := by
        simp only [hilbertKTState, Finset.sum_range_succ]
        abel
      rw [hstateSucc, radialKTWealth]
      calc
        ktPotential (T + 1) endowment ‖hilbertKTState feedback T - feedback T‖ ≤
            ktPotential T endowment ‖hilbertKTState feedback T‖ *
              (1 - inner ℝ (feedback T) (hilbertKTState feedback T) / ((T : ℝ) + 1)) := by
          exact hstep.trans_eq (by ring)
        _ ≤ radialKTWealth endowment feedback T *
            (1 - inner ℝ (feedback T) (hilbertKTState feedback T) / ((T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (ih hprevious) hfactor

/-- Telescoped wealth-based radial KT inequality. -/
theorem radialKTWealth_telescope
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ) {endowment : ℝ} (hendowment : 0 < endowment)
    (feedback : ℕ → H) (hfeedback : ∀ t < T, ‖feedback t‖ ≤ 1) :
    ∑ t ∈ Finset.range T,
        inner ℝ (feedback t) (radialKTWealthAction endowment feedback t) ≤
      endowment - ktPotential T endowment ‖hilbertKTState feedback T‖ := by
  have hwealth : ∑ t ∈ Finset.range T,
      inner ℝ (feedback t) (radialKTWealthAction endowment feedback t) =
        endowment - radialKTWealth endowment feedback T := by
    induction T with
    | zero => simp [radialKTWealth]
    | succ T ih =>
        rw [Finset.sum_range_succ,
          ih (fun t ht => hfeedback t (Nat.lt_succ_of_lt ht)), radialKTWealth_succ]
        ring
  rw [hwealth]
  linarith [radialKTWealth_potential_lower_bound T hendowment feedback hfeedback]

/-- Telescoped potential-based radial KT inequality. -/
theorem radialKT_telescope
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : ℕ) {endowment : ℝ} (hendowment : 0 < endowment)
    (feedback : ℕ → H)
    (hfeedback : ∀ t < T, ‖feedback t‖ ≤ 1) :
    ∑ t ∈ Finset.range T,
        inner ℝ (feedback t) (radialKTAction endowment feedback t) ≤
      endowment -
        ktPotential T endowment ‖hilbertKTState feedback T‖ := by
  induction T with
  | zero =>
      simp [hilbertKTState, ktPotential_zero_zero]
  | succ T ih =>
      have hprevious : ∀ t < T, ‖feedback t‖ ≤ 1 := by
        intro t ht
        exact hfeedback t (Nat.lt_succ_of_lt ht)
      have hih := ih hprevious
      have hstate := norm_hilbertKTState_le feedback T hprevious
      have hstep := radialKT_one_step (Nat.succ_pos T) hendowment
        (hilbertKTState feedback T) (feedback T) (by norm_num; exact hstate)
        (hfeedback T (Nat.lt_succ_self T))
      change ktPotential T endowment ‖hilbertKTState feedback T‖ -
          inner ℝ (feedback T) (radialKTAction endowment feedback T) ≥
        ktPotential (T + 1) endowment
          ‖hilbertKTState feedback T - feedback T‖ at hstep
      have hstateSucc : hilbertKTState feedback (T + 1) =
          hilbertKTState feedback T - feedback T := by
        simp only [hilbertKTState, Finset.sum_range_succ]
        abel
      rw [Finset.sum_range_succ, hstateSucc]
      linarith

/-- Radial KT is a valid Hilbert-space base learner on unit-ball feedback.

Its comparator bound is the scalar KT conjugate evaluated at the comparator
norm.  This supplies a concrete base learner for the Hilbert-space transfer.
-/
theorem radialKT_local_regret
    {T : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {endowment : ℝ} (hendowment : 0 < endowment)
    (feedback : Fin T → H) (hfeedback : ∀ t, ‖feedback t‖ ≤ 1) :
    RealizedHilbertRegretBound
      (fun t => radialKTAction endowment
        (extendFinHilbertFeedback feedback) t.val)
      feedback (fun comparator =>
        endowment + ktConjugate T endowment ‖comparator‖) := by
  intro comparator
  let extended := extendFinHilbertFeedback feedback
  have hext : ∀ t < T, ‖extended t‖ ≤ 1 := by
    intro t ht
    simp only [extended, extendFinHilbertFeedback, dite_eq_left ht]
    exact hfeedback ⟨t, ht⟩
  have htelescope := radialKT_telescope T hendowment extended hext
  have hstate := norm_hilbertKTState_le extended T hext
  have hstateMem : ‖hilbertKTState extended T‖ ∈ ktReachableStateDomain T := by
    change |‖hilbertKTState extended T‖| ≤ (T : ℝ)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hstate
  have hfenchel := kt_fenchel_young_reachable T hendowment
    (v := ‖comparator‖) (s := ‖hilbertKTState extended T‖) hstateMem
  have hcauchy : inner ℝ (hilbertKTState extended T) comparator ≤
      ‖comparator‖ * ‖hilbertKTState extended T‖ := by
    calc
      inner ℝ (hilbertKTState extended T) comparator ≤
          |inner ℝ (hilbertKTState extended T) comparator| := le_abs_self _
      _ ≤ ‖hilbertKTState extended T‖ * ‖comparator‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖comparator‖ * ‖hilbertKTState extended T‖ := mul_comm _ _
  have hrewrite :
      ∑ t ∈ Finset.range T,
          inner ℝ (extended t)
            (radialKTAction endowment extended t - comparator) =
        (∑ t ∈ Finset.range T,
          inner ℝ (extended t) (radialKTAction endowment extended t)) +
            inner ℝ (hilbertKTState extended T) comparator := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
    unfold hilbertKTState
    rw [inner_neg_left, sum_inner]
    ring
  have hrange : ∑ t ∈ Finset.range T,
      inner ℝ (extended t)
        (radialKTAction endowment extended t - comparator) ≤
      endowment + ktConjugate T endowment ‖comparator‖ := by
    rw [hrewrite]
    linarith
  rw [← Fin.sum_univ_eq_sum_range] at hrange
  simpa [extended, extendFinHilbertFeedback] using hrange

/-- Wealth-based radial KT has the same comparator bound. -/
theorem radialKT_wealth_local_regret
    {T : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {endowment : ℝ} (hendowment : 0 < endowment)
    (feedback : Fin T → H) (hfeedback : ∀ t, ‖feedback t‖ ≤ 1) :
    RealizedHilbertRegretBound
      (fun t => radialKTWealthAction endowment
        (extendFinHilbertFeedback feedback) t.val)
      feedback (fun comparator =>
        endowment + ktConjugate T endowment ‖comparator‖) := by
  intro comparator
  let extended := extendFinHilbertFeedback feedback
  have hext : ∀ t < T, ‖extended t‖ ≤ 1 := by
    intro t ht
    simp only [extended, extendFinHilbertFeedback, dite_eq_left ht]
    exact hfeedback ⟨t, ht⟩
  have htelescope := radialKTWealth_telescope T hendowment extended hext
  have hstate := norm_hilbertKTState_le extended T hext
  have hstateMem : ‖hilbertKTState extended T‖ ∈ ktReachableStateDomain T := by
    change |‖hilbertKTState extended T‖| ≤ (T : ℝ)
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hstate
  have hfenchel := kt_fenchel_young_reachable T hendowment
    (v := ‖comparator‖) (s := ‖hilbertKTState extended T‖) hstateMem
  have hcauchy : inner ℝ (hilbertKTState extended T) comparator ≤
      ‖comparator‖ * ‖hilbertKTState extended T‖ := by
    calc
      inner ℝ (hilbertKTState extended T) comparator ≤
          |inner ℝ (hilbertKTState extended T) comparator| := le_abs_self _
      _ ≤ ‖hilbertKTState extended T‖ * ‖comparator‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖comparator‖ * ‖hilbertKTState extended T‖ := mul_comm _ _
  have hrewrite :
      ∑ t ∈ Finset.range T,
          inner ℝ (extended t)
            (radialKTWealthAction endowment extended t - comparator) =
        (∑ t ∈ Finset.range T,
          inner ℝ (extended t) (radialKTWealthAction endowment extended t)) +
            inner ℝ (hilbertKTState extended T) comparator := by
    simp_rw [inner_sub_right, Finset.sum_sub_distrib]
    unfold hilbertKTState
    rw [inner_neg_left, sum_inner]
    ring
  have hrange : ∑ t ∈ Finset.range T,
      inner ℝ (extended t)
        (radialKTWealthAction endowment extended t - comparator) ≤
      endowment + ktConjugate T endowment ‖comparator‖ := by
    rw [hrewrite]
    linarith
  rw [← Fin.sum_univ_eq_sum_range] at hrange
  simpa [extended, extendFinHilbertFeedback] using hrange

/-- Global bounded subgradients imply the Hilbert-space Lipschitz estimate.

Proof: choose supporting subgradients at the two endpoints and use
Cauchy--Schwarz. This is the Hilbert analogue of paper equation
`eq:gradient-difference-bound`.
-/
theorem hilbertSubgradientBound_implies_lipschitz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {gradientBound : ℝ} (_hgradientBound : 0 ≤ gradientBound)
    {loss : H → ℝ}
    (hloss : UniformlyBoundedHilbertSubgradients gradientBound loss) :
    ∀ x y : H, |loss x - loss y| ≤ gradientBound * ‖x - y‖ := by
  intro x y
  rcases hloss.2.1 x with ⟨gx, hgx⟩
  rcases hloss.2.1 y with ⟨gy, hgy⟩
  have hgxnorm := hloss.2.2 x gx hgx
  have hgynorm := hloss.2.2 y gy hgy
  have hxySupport := hgx y
  have hyxSupport := hgy x
  have hxyInner : loss x - loss y ≤ inner ℝ gx (x - y) := by
    rw [show y - x = -(x - y) by abel, inner_neg_right] at hxySupport
    linarith
  have hyxInner : loss y - loss x ≤ inner ℝ gy (y - x) := by
    rw [show x - y = -(y - x) by abel, inner_neg_right] at hyxSupport
    linarith
  have hxy : loss x - loss y ≤ gradientBound * ‖x - y‖ :=
    hxyInner.trans <| (le_abs_self _).trans <|
      (abs_real_inner_le_norm gx (x - y)).trans <|
        mul_le_mul_of_nonneg_right hgxnorm (norm_nonneg _)
  have hyx : loss y - loss x ≤ gradientBound * ‖x - y‖ := by
    calc
      loss y - loss x ≤ inner ℝ gy (y - x) := hyxInner
      _ ≤ |inner ℝ gy (y - x)| := le_abs_self _
      _ ≤ ‖gy‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ = ‖gy‖ * ‖x - y‖ := by rw [norm_sub_rev]
      _ ≤ gradientBound * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hgynorm (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith, hxy⟩

private lemma standardGaussian_abs_moment_pos :
    0 < ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).abs
  rw [integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hint]
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hsupp : Function.support (fun x : ℝ => |x|) = {0}ᶜ := by
    ext x
    simp [Function.mem_support]
  rw [hsupp, measure_compl (measurableSet_singleton 0)]
  · simp
  · exact measure_ne_top _ _

private lemma integral_abs_inner_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    (∫ z : E, |inner ℝ z v| ∂(stdGaussian E)) =
      ‖v‖ * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
  let L : StrongDual ℝ E := innerSL ℝ v
  let variance : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg ‖v‖⟩
  have hmap : (stdGaussian E).map L = gaussianReal 0 variance := by
    rw [IsGaussian.map_eq_gaussianReal]
    simp only [integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    congr 1
    dsimp [L]
    rw [innerSL_apply_norm, Real.toNNReal_of_nonneg (sq_nonneg ‖v‖)]
    dsimp [variance]
    rfl
  have hscale : (gaussianReal 0 1).map (fun x : ℝ => ‖v‖ * x) =
      gaussianReal 0 variance := by
    have hvariance : NNReal.mk (‖v‖ ^ 2) (sq_nonneg ‖v‖) = variance := by
      apply NNReal.eq
      rfl
    rw [← hvariance]
    simpa using gaussianReal_map_const_mul
      (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ‖v‖
  calc
    (∫ z : E, |inner ℝ z v| ∂(stdGaussian E)) =
        ∫ z : E, |L z| ∂(stdGaussian E) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [L, innerSL_apply_apply, real_inner_comm]
    _ = ∫ y : ℝ, |y| ∂((stdGaussian E).map L) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y : ℝ, |y| ∂(gaussianReal 0 variance) := by rw [hmap]
    _ = ∫ x : ℝ, |‖v‖ * x| ∂(gaussianReal 0 1) := by
      rw [← hscale, integral_map (by fun_prop) (by fun_prop)]
    _ = ‖v‖ * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) := by
      simp_rw [abs_mul, abs_of_nonneg (norm_nonneg v)]
      rw [integral_const_mul]

/-- A scalar projection inequality for every direction lifts to the
corresponding finite sum of Hilbert norms.

Proof: restrict to the finite-dimensional span of `vector`, integrate the
assumed inequality against its standard Gaussian measure, and use that the
expected absolute projection is a fixed positive constant times the norm.
-/
theorem finite_inner_projection_sum_comparison
    {Index H : Type*} [Fintype Index]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (vector : Index → H) (left right : Index → ℝ)
    (hprojection : ∀ z : H,
      ∑ k, left k * |inner ℝ z (vector k)| ≤
        ∑ k, right k * |inner ℝ z (vector k)|) :
    ∑ k, left k * ‖vector k‖ ≤
      ∑ k, right k * ‖vector k‖ := by
  let E := Submodule.span ℝ (Set.range vector)
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range vector)
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let v : Index → E := fun k =>
    ⟨vector k, Submodule.subset_span (Set.mem_range_self k)⟩
  let μ : Measure E := stdGaussian E
  let c : ℝ := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hc : 0 < c := standardGaussian_abs_moment_pos
  have hpoint (z : E) :
      ∑ k, left k * |inner ℝ z (v k)| ≤
        ∑ k, right k * |inner ℝ z (v k)| := by
    have h := hprojection (z : H)
    have hinner (k : Index) :
        inner ℝ z (v k) = inner ℝ (z : H) (vector k) := rfl
    simpa only [hinner] using h
  have habsIntegrable (k : Index) :
      Integrable (fun z : E => |inner ℝ z (v k)|) μ := by
    have h := (IsGaussian.integrable_dual μ (innerSL ℝ (v k))).abs
    simpa only [μ, innerSL_apply_apply, real_inner_comm] using h
  have hleftIntegrable : Integrable
      (fun z : E => ∑ k, left k * |inner ℝ z (v k)|) μ := by
    apply integrable_finsetSum
    intro k hk
    exact (habsIntegrable k).const_mul (left k)
  have hrightIntegrable : Integrable
      (fun z : E => ∑ k, right k * |inner ℝ z (v k)|) μ := by
    apply integrable_finsetSum
    intro k hk
    exact (habsIntegrable k).const_mul (right k)
  have hint := integral_mono hleftIntegrable hrightIntegrable hpoint
  have hmoment (k : Index) :
      (∫ z : E, |inner ℝ z (v k)| ∂μ) = ‖vector k‖ * c := by
    have h := integral_abs_inner_stdGaussian (v k)
    have hvnorm : ‖v k‖ = ‖vector k‖ := rfl
    simpa only [μ, c, hvnorm] using h
  rw [integral_finsetSum] at hint
  · rw [integral_finsetSum] at hint
    · simp_rw [integral_const_mul, hmoment] at hint
      have hscaled : (∑ k, left k * ‖vector k‖) * c ≤
          (∑ k, right k * ‖vector k‖) * c := by
        simpa only [mul_assoc, Finset.sum_mul] using hint
      apply (mul_le_mul_iff_right₀ hc).mp
      simpa only [mul_comm] using hscaled
    · intro k hk
      exact (habsIntegrable k).const_mul (right k)
  · intro k hk
    exact (habsIntegrable k).const_mul (left k)

/-- The scalar cut conditions dominate Hilbert-valued disagreement.

Paper Section `sec:extensions`. The proof restricts to the finite-dimensional
span of the finitely many differences, applies scalar cut domination to real
Gaussian projections, averages, and cancels the common positive first
absolute Gaussian moment.
-/
theorem admissible_dominates_hilbertDisagreement
    {Node H : Type*} [Fintype Node] [Nonempty Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (β : EdgeWeights Node) (hβ : β.Admissible)
    (prediction : Node → H) :
    hilbertDisagreement prediction ≤ weightedHilbertTV β prediction := by
  let vector : Node × Node → H := fun p => prediction p.1 - prediction p.2
  let left : Node × Node → ℝ := fun _ => 1 / (nodeCount Node : ℝ) ^ 2
  let right : Node × Node → ℝ := fun p => (1 / 2 : ℝ) * β p.1 p.2
  have hprojection (z : H) :
      ∑ p, left p * |inner ℝ z (vector p)| ≤
        ∑ p, right p * |inner ℝ z (vector p)| := by
    have hscalar := (cut_characterization β).mp hβ
      (fun i => inner ℝ z (prediction i))
    unfold completeDisagreement weightedTV at hscalar
    dsimp [left, right, vector]
    simp only [Fintype.sum_prod_type, inner_sub_right]
    simp only [← Finset.mul_sum]
    convert hscalar using 1 <;> ring_nf
    all_goals simp only [Finset.sum_mul]
  have h := finite_inner_projection_sum_comparison vector left right hprojection
  unfold hilbertDisagreement weightedHilbertTV
  dsimp [left, right, vector] at h
  simp only [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum] at h
  convert h using 1 <;> ring_nf
  all_goals simp only [Finset.sum_mul]

/-- The Hilbert correction sums to zero. -/
theorem hilbertCorrection_sum_eq_zero
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → H) :
    ∑ i, hilbertCorrection gradientBound β prediction i = 0 := by
  let S : H := ∑ i, ∑ j, β i j • edgeUnit (prediction i - prediction j)
  have hswap : S = -S := by
    calc
      S = ∑ j, ∑ i, β i j • edgeUnit (prediction i - prediction j) := by
        dsimp [S]
        exact Finset.sum_comm
      _ = ∑ j, ∑ i, -(β j i • edgeUnit (prediction j - prediction i)) := by
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [← β.symmetric j i, show prediction i - prediction j =
            -(prediction j - prediction i) by abel, edgeUnit_neg, smul_neg]
      _ = -S := by simp [S]
  have hS : S = 0 := by
    have htwo : (2 : ℝ) • S = 0 := by
      calc
        (2 : ℝ) • S = S + S := two_smul ℝ S
        _ = S + -S := congrArg (fun x => S + x) hswap
        _ = 0 := add_neg_cancel S
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  unfold hilbertCorrection
  change ∑ i, (gradientBound * (nodeCount Node : ℝ)) •
      (∑ j, β i j • edgeUnit (prediction i - prediction j)) = 0
  rw [← Finset.smul_sum]
  change (gradientBound * (nodeCount Node : ℝ)) • S = 0
  rw [hS, smul_zero]

/-- The Hilbert correction pays exactly weighted norm total variation.

Paper first two correction identities in Section `sec:extensions`.
-/
theorem hilbertCorrection_payment
    {Node H : Type*} [Fintype Node] [Nonempty Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → H) (comparator : H) :
    average (fun i => inner ℝ
      (hilbertCorrection gradientBound β prediction i)
      (prediction i - comparator)) =
      gradientBound * weightedHilbertTV β prediction := by
  let f : Node → Node → ℝ := fun i j =>
    β i j * inner ℝ (edgeUnit (prediction i - prediction j))
      (prediction i - comparator)
  let S : ℝ := ∑ i, ∑ j, f i j
  let D : ℝ := ∑ i, ∑ j, β i j * ‖prediction i - prediction j‖
  have hlocal (i j : Node) : f i j + f j i =
      β i j * ‖prediction i - prediction j‖ := by
    dsimp [f]
    rw [← β.symmetric i j, show prediction j - prediction i =
      -(prediction i - prediction j) by abel, edgeUnit_neg, inner_neg_left]
    rw [β.symmetric i j]
    rw [← mul_add]
    congr 1
    rw [← sub_eq_add_neg, ← inner_sub_right]
    have hvec : (prediction i - comparator) - (prediction j - comparator) =
        prediction i - prediction j := by abel
    rw [hvec, inner_edgeUnit_self]
  have htranspose : (∑ i, ∑ j, f j i) = S := by
    dsimp [S]
    rw [Finset.sum_comm]
  have hpair : 2 * S = D := by
    calc
      2 * S = S + S := by ring
      _ = (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by
        rw [htranspose]
      _ = ∑ i, ∑ j, (f i j + f j i) := by
        simp only [Finset.sum_add_distrib]
      _ = D := by
        simp_rw [hlocal]
        rfl
  have hinner (i : Node) :
      inner ℝ (hilbertCorrection gradientBound β prediction i)
          (prediction i - comparator) =
        (gradientBound * (nodeCount Node : ℝ)) * ∑ j, f i j := by
    unfold hilbertCorrection
    rw [inner_smul_left, sum_inner]
    simp only [RCLike.conj_to_real, inner_smul_left, f, Finset.mul_sum]
  have hcard : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Node ≠ 0)
  unfold average weightedHilbertTV
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  change (gradientBound * (nodeCount Node : ℝ) * S) /
      (nodeCount Node : ℝ) = gradientBound * ((1 / 2 : ℝ) * D)
  rw [← hpair]
  field_simp [hcard]

/-- A Hilbert correction coordinate has norm at most `G κ_i`.

Paper third correction identity in Section `sec:extensions`.
-/
theorem norm_hilbertCorrection_le
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (β : EdgeWeights Node) (prediction : Node → H) (i : Node) :
    ‖hilbertCorrection gradientBound β prediction i‖ ≤
      gradientBound * incidentLoad β i := by
  have hcard : 0 ≤ (nodeCount Node : ℝ) := Nat.cast_nonneg _
  have hfactor : 0 ≤ gradientBound * (nodeCount Node : ℝ) :=
    mul_nonneg hgradientBound hcard
  unfold hilbertCorrection incidentLoad
  rw [norm_smul, Real.norm_of_nonneg hfactor]
  calc
    (gradientBound * (nodeCount Node : ℝ)) *
        ‖∑ j, β i j • edgeUnit (prediction i - prediction j)‖ ≤
      (gradientBound * (nodeCount Node : ℝ)) *
        ∑ j, ‖β i j • edgeUnit (prediction i - prediction j)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ (gradientBound * (nodeCount Node : ℝ)) * ∑ j, β i j := by
      gcongr with j
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (β.nonnegative i j)]
      exact mul_le_of_le_one_right (β.nonnegative i j)
        (norm_edgeUnit_le_one (prediction i - prediction j))
    _ = gradientBound * ((nodeCount Node : ℝ) * ∑ j, β i j) := by ring

/-- Fixed local scaling puts Hilbert augmented feedback in the unit ball. -/
theorem norm_normalizedHilbertFeedback_le_one
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradientBound : ℝ) (hgradientBound : 0 < gradientBound)
    (β : EdgeWeights Node) (prediction subgradient : Node → H)
    (hsubgradient : ∀ i, ‖subgradient i‖ ≤ gradientBound) (i : Node) :
    ‖normalizedHilbertFeedback gradientBound β prediction subgradient i‖ ≤ 1 := by
  have hcorrection := norm_hilbertCorrection_le gradientBound hgradientBound.le β prediction i
  have hscale := localScale_pos gradientBound hgradientBound β i
  have haug : ‖subgradient i + hilbertCorrection gradientBound β prediction i‖ ≤
      localScale gradientBound β i := by
    calc
      ‖subgradient i + hilbertCorrection gradientBound β prediction i‖ ≤
          ‖subgradient i‖ + ‖hilbertCorrection gradientBound β prediction i‖ :=
        norm_add_le _ _
      _ ≤ gradientBound + gradientBound * incidentLoad β i :=
        add_le_add (hsubgradient i) hcorrection
      _ = localScale gradientBound β i := by
        unfold localScale
        ring
  unfold normalizedHilbertFeedback
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
  calc
    (localScale gradientBound β i)⁻¹ *
        ‖subgradient i + hilbertCorrection gradientBound β prediction i‖ ≤
      (localScale gradientBound β i)⁻¹ * localScale gradientBound β i :=
        mul_le_mul_of_nonneg_left haug (inv_nonneg.mpr hscale.le)
    _ = 1 := inv_mul_cancel₀ hscale.ne'

/-- Hilbert-space network-to-augmented-linear one-round reduction. -/
theorem hilbertOneRoundNetworkToLinearReduction
    {Node Time H : Type*} [Fintype Node] [Nonempty Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) (t : Time) (comparator : H) :
    play.roundRegret t comparator ≤ average (fun i => inner ℝ
      (play.subgradient t i + hilbertCorrection game.gradientBound correction.weights
        (play.prediction t) i) (play.prediction t i - comparator)) := by
  let gradientBound := game.gradientBound
  have hgradientBound := game.gradientBound_pos
  let β := correction.weights
  have hadmissible := correction.admissible
  let loss := play.loss t
  let subgradient := play.subgradient t
  have hloss := play.loss_valid t
  have horacle := play.oracle_valid t
  let x := play.prediction t
  have hpoint (i j : Node) :
      loss j (x i) - loss j comparator ≤
        gradientBound * ‖x i - x j‖ +
          inner ℝ (subgradient j) (x j - comparator) := by
    have hlip := hilbertSubgradientBound_implies_lipschitz hgradientBound.le
      (hloss j) (x i) (x j)
    have hlocal := horacle j comparator
    have hcross : loss j (x i) - loss j (x j) ≤
        gradientBound * ‖x i - x j‖ :=
      (le_abs_self _).trans hlip
    have hdiag : loss j (x j) - loss j comparator ≤
        inner ℝ (subgradient j) (x j - comparator) := by
      rw [show comparator - x j = -(x j - comparator) by abel,
        inner_neg_right] at hlocal
      linarith
    linarith
  have hcard : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Node)
  have hlinearized : hilbertNetworkRoundRegret loss x comparator ≤
      gradientBound * hilbertDisagreement x +
        average (fun j => inner ℝ (subgradient j) (x j - comparator)) := by
    unfold hilbertNetworkRoundRegret hilbertDisagreement average
    calc
      (∑ i, ∑ j, (loss j (x i) - loss j comparator)) /
          (nodeCount Node : ℝ) ^ 2 ≤
        (∑ i, ∑ j, (gradientBound * ‖x i - x j‖ +
          inner ℝ (subgradient j) (x j - comparator))) /
            (nodeCount Node : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j)
          (sq_nonneg _)
      _ = gradientBound *
              ((∑ i, ∑ j, ‖x i - x j‖) / (nodeCount Node : ℝ) ^ 2) +
            (∑ j, inner ℝ (subgradient j) (x j - comparator)) /
              (nodeCount Node : ℝ) := by
          simp only [Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          simp only [nodeCount]
          field_simp [hcard.ne']
  have hdom := admissible_dominates_hilbertDisagreement β hadmissible x
  have hpayment := hilbertCorrection_payment gradientBound β x comparator
  calc
    hilbertNetworkRoundRegret loss x comparator ≤
      gradientBound * hilbertDisagreement x +
        average (fun j => inner ℝ (subgradient j) (x j - comparator)) := hlinearized
    _ ≤ gradientBound * weightedHilbertTV β x +
        average (fun j => inner ℝ (subgradient j) (x j - comparator)) := by
          gcongr
    _ = average (fun i => inner ℝ
        (subgradient i + hilbertCorrection gradientBound β x i)
        (x i - comparator)) := by
          rw [← hpayment]
          unfold average
          simp only [inner_add_left, Finset.sum_add_distrib]
          ring

namespace EdgeCorrection

variable {Node Time H : Type*} [Fintype Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {game : OnlineLearningGame Node}

theorem hilbertFeedback_bounded (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) (t : Time) (i : Node) :
    ‖correction.hilbertFeedback play t i‖ ≤ 1 :=
  norm_normalizedHilbertFeedback_le_one game.gradientBound game.gradientBound_pos
    correction.weights (play.prediction t) (play.subgradient t) (play.subgradient_bound t) i

theorem playedHilbertAction_eq (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) (t : Time) :
    playedHilbertAction game.gradientBound correction.weights
      (correction.hilbertAction play t) = play.prediction t := by
  funext i
  exact inv_smul_smul₀ (correction.scale_pos i).ne' _

theorem hilbertFeedback_identity (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) (t : Time) (i : Node) (u : H) :
    inner ℝ (play.subgradient t i + hilbertCorrection game.gradientBound correction.weights
        (play.prediction t) i) (play.prediction t i - u) =
      inner ℝ (correction.hilbertFeedback play t i)
        (correction.hilbertAction play t i - correction.scale i • u) := by
  dsimp [hilbertFeedback, hilbertAction, normalizedHilbertFeedback]
  rw [← smul_sub, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  change _ = (correction.scale i)⁻¹ * (correction.scale i * _)
  rw [inv_mul_cancel_left₀ (correction.scale_pos i).ne']

end EdgeCorrection

/-- Nodewise transfer for Hilbert-space learners (paper `sec:extensions`). -/
theorem hilbertBlackBoxNodewiseTransfer
    {Node Time H : Type*} [Fintype Node] [Nonempty Node] [Fintype Time]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay Time H) {bound : Node → H → ℝ}
    (hbase : correction.HasHilbertRegretBounds play bound) (u : H) :
    play.regret u ≤ average (fun i => bound i (correction.scale i • u)) := by
  have hround (t : Time) : play.roundRegret t u ≤ average (fun i => inner ℝ
      (correction.hilbertFeedback play t i)
      (correction.hilbertAction play t i - correction.scale i • u)) := by
    simpa only [correction.hilbertFeedback_identity] using
      hilbertOneRoundNetworkToLinearReduction correction play t u
  calc
    play.regret u ≤ ∑ t, average (fun i => inner ℝ
        (correction.hilbertFeedback play t i)
        (correction.hilbertAction play t i - correction.scale i • u)) :=
      Finset.sum_le_sum fun t _ => hround t
    _ = average (fun i => ∑ t, inner ℝ (correction.hilbertFeedback play t i)
        (correction.hilbertAction play t i - correction.scale i • u)) := sum_average _
    _ ≤ _ := average_mono fun i => hbase i _

/-- Proportional-endowment radial KT run on the corrected Hilbert feedback. -/
def IsLocallyScaledRadialKTTrace
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay (Fin T) H) (ε : ℝ) : Prop :=
  ∀ i, IsRadialKTTrace (proportionalEndowment ε correction.scale i)
    (fun t => correction.hilbertAction play t i) (fun t => correction.hilbertFeedback play t i)

/-- The radial KT network bound is the same envelope evaluated at `λ̄ ‖u‖`. -/
theorem locally_scaled_radial_kt_network_regret
    {Node H : Type*} [Fintype Node] [Nonempty Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay (Fin T) H) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (htrace : IsLocallyScaledRadialKTTrace correction play ε) (u : H) :
    play.regret u ≤ ktEnvelope T ε (correction.averageScale * ‖u‖) := by
  have hbase : correction.HasHilbertRegretBounds play (fun i v =>
      proportionalEndowment ε correction.scale i +
        ktConjugate T (proportionalEndowment ε correction.scale i) ‖v‖) := by
    intro i
    convert radialKT_local_regret
      (proportionalEndowment_pos hε correction.scale_pos i)
      (fun t => correction.hilbertFeedback play t i)
      (fun t => correction.hilbertFeedback_bounded play t i) using 1
    exact funext (htrace i)
  have htransfer := hilbertBlackBoxNodewiseTransfer correction play hbase u
  simp only [norm_smul, Real.norm_of_nonneg (correction.scale_pos _).le] at htransfer
  exact htransfer.trans (average_kt_envelope hT hε correction.scale_pos ‖u‖)

/-- Proportional-endowment wealth-based radial KT at every node. -/
def IsLocallyScaledRadialWealthKTTrace
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℕ} {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay (Fin T) H) (ε : ℝ) : Prop :=
  ∀ i, IsRadialWealthKTTrace (proportionalEndowment ε correction.scale i)
    (fun t => correction.hilbertAction play t i) (fun t => correction.hilbertFeedback play t i)

/-- The wealth-based radial KT network bound is the same envelope evaluated at `λ̄ ‖u‖`. -/
theorem locally_scaled_radial_wealth_kt_network_regret
    {Node H : Type*} [Fintype Node] [Nonempty Node]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.HilbertPlay (Fin T) H) (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (htrace : IsLocallyScaledRadialWealthKTTrace correction play ε) (u : H) :
    play.regret u ≤ ktEnvelope T ε (correction.averageScale * ‖u‖) := by
  have hbase : correction.HasHilbertRegretBounds play (fun i v =>
      proportionalEndowment ε correction.scale i +
        ktConjugate T (proportionalEndowment ε correction.scale i) ‖v‖) := by
    intro i
    convert radialKT_wealth_local_regret
      (proportionalEndowment_pos hε correction.scale_pos i)
      (fun t => correction.hilbertFeedback play t i)
      (fun t => correction.hilbertFeedback_bounded play t i) using 1
    exact funext (htrace i)
  have htransfer := hilbertBlackBoxNodewiseTransfer correction play hbase u
  simp only [norm_smul, Real.norm_of_nonneg (correction.scale_pos _).le] at htransfer
  exact htransfer.trans (average_kt_envelope hT hε correction.scale_pos ‖u‖)

private def hilbertEdgeNorm
    {Node H : Type*} [NormedAddCommGroup H]
    (prediction : Node → H) : Sym2 Node → ℝ :=
  Sym2.lift ⟨fun i j => ‖prediction i - prediction j‖, fun i j => by
    dsimp
    rw [norm_sub_rev]⟩

@[simp] private lemma hilbertEdgeNorm_mk
    {Node H : Type*} [NormedAddCommGroup H]
    (prediction : Node → H) (i j : Node) :
    hilbertEdgeNorm prediction s(i, j) = ‖prediction i - prediction j‖ := rfl

private lemma norm_sub_le_walk_edge_sum
    {Node H : Type*} [NormedAddCommGroup H]
    {graph : SimpleGraph Node} (prediction : Node → H)
    {a b : Node} (walk : graph.Walk a b) :
    ‖prediction a - prediction b‖ ≤
      (walk.edges.map (hilbertEdgeNorm prediction)).sum := by
  induction walk with
  | nil => simp
  | @cons a b c hab walk ih =>
      rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
        hilbertEdgeNorm_mk]
      exact (norm_sub_le_norm_sub_add_norm_sub
        (prediction a) (prediction b) (prediction c)).trans
        (add_le_add_right ih _)

private lemma orderedPairEdgeNorm_single
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    (prediction : Node → H) (u v : Node) (huv : u ≠ v) :
    (∑ i, ∑ j,
      if s(i, j) = s(u, v) then hilbertEdgeNorm prediction s(i, j) else 0) =
      2 * hilbertEdgeNorm prediction s(u, v) := by
  simp only [Sym2.eq_iff]
  have hor (i j : Node) :
      (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then
          hilbertEdgeNorm prediction s(i, j) else 0) =
        (if i = u then if j = v then
          hilbertEdgeNorm prediction s(u, v) else 0 else 0) +
        (if i = v then if j = u then
          hilbertEdgeNorm prediction s(v, u) else 0 else 0) := by
    split_ifs <;> aesop
  simp_rw [hor, Finset.sum_add_distrib]
  simp
  rw [norm_sub_rev]
  ring

private lemma half_ordered_edge_sum_eq_list_sum
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    (prediction : Node → H) (edges : List (Sym2 Node))
    (hnodup : edges.Nodup) (hnotDiag : ∀ edge ∈ edges, ¬edge.IsDiag) :
    (1 / 2 : ℝ) *
        (∑ i, ∑ j,
          if s(i, j) ∈ edges then hilbertEdgeNorm prediction s(i, j) else 0) =
      (edges.map (hilbertEdgeNorm prediction)).sum := by
  induction edges with
  | nil => simp
  | cons edge edges ih =>
      rw [List.nodup_cons] at hnodup
      have htail : ∀ e ∈ edges, ¬e.IsDiag := by
        intro e he
        exact hnotDiag e (List.mem_cons_of_mem edge he)
      have hhead :
          (∑ i, ∑ j,
            if s(i, j) = edge then hilbertEdgeNorm prediction s(i, j) else 0) =
            2 * hilbertEdgeNorm prediction edge := by
        induction edge using Sym2.inductionOn with
        | _ u v =>
            apply orderedPairEdgeNorm_single prediction u v
            simpa only [Sym2.mk_isDiag_iff] using
              hnotDiag s(u, v) (by simp)
      have hsplit (i j : Node) :
          (if s(i, j) ∈ edge :: edges then
              hilbertEdgeNorm prediction s(i, j) else 0) =
            (if s(i, j) = edge then hilbertEdgeNorm prediction s(i, j) else 0) +
              if s(i, j) ∈ edges then
                hilbertEdgeNorm prediction s(i, j) else 0 := by
        by_cases heq : s(i, j) = edge
        · subst edge
          simp [hnodup.1]
        · by_cases hmem : s(i, j) ∈ edges <;> simp [heq, hmem]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hhead, List.map_cons, List.sum_cons]
      calc
        (1 / 2 : ℝ) *
            (2 * hilbertEdgeNorm prediction edge +
              ∑ i, ∑ j, if s(i, j) ∈ edges then
                hilbertEdgeNorm prediction s(i, j) else 0) =
            hilbertEdgeNorm prediction edge +
              (1 / 2 : ℝ) *
                (∑ i, ∑ j, if s(i, j) ∈ edges then
                  hilbertEdgeNorm prediction s(i, j) else 0) := by ring
        _ = hilbertEdgeNorm prediction edge +
            (edges.map (hilbertEdgeNorm prediction)).sum := by
          rw [ih hnodup.2 htail]

private lemma norm_sub_le_route_ordered_sum
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    {graph : SimpleGraph Node} (routes : PathSystem graph)
    (prediction : Node → H) (a b : Node) :
    ‖prediction a - prediction b‖ ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        if routes.UsesEdge a b i j then ‖prediction i - prediction j‖ else 0 := by
  calc
    ‖prediction a - prediction b‖ ≤
        ((routes.route a b).edges.map (hilbertEdgeNorm prediction)).sum :=
      norm_sub_le_walk_edge_sum prediction (routes.route a b)
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
        if routes.UsesEdge a b i j then ‖prediction i - prediction j‖ else 0 := by
      rw [← half_ordered_edge_sum_eq_list_sum prediction
        (routes.route a b).edges
        (routes.isPath a b).isTrail.edges_nodup
        (fun edge hedge => graph.not_isDiag_of_mem_edgeSet
          ((routes.route a b).edges_subset_edgeSet hedge))]
      apply congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by
          by_cases h : s(i, j) ∈ (routes.route a b).edges <;>
            simp [PathSystem.UsesEdge, h]

private lemma hilbertDisagreement_le_pathWeights
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    {graph : SimpleGraph Node} (routes : PathSystem graph)
    (prediction : Node → H) :
    hilbertDisagreement prediction ≤
      weightedHilbertTV routes.pathWeights prediction := by
  let c : ℝ := 1 / ((nodeCount Node : ℝ) ^ 2)
  let term : Node → Node → Node → Node → ℝ := fun a b i j =>
    if routes.UsesEdge a b i j then ‖prediction i - prediction j‖ else 0
  have hsum :
      (∑ a, ∑ b, ‖prediction a - prediction b‖) ≤
        ∑ a, ∑ b, (1 / 2 : ℝ) * ∑ i, ∑ j, term a b i j := by
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      simpa only [term] using norm_sub_le_route_ordered_sum routes prediction a b
  have hexchange :
      (∑ a, ∑ b, ∑ i, ∑ j, term a b i j) =
        ∑ i, ∑ j, ∑ a, ∑ b, term a b i j := by
    calc
      (∑ a, ∑ b, ∑ i, ∑ j, term a b i j) =
          ∑ a, ∑ i, ∑ b, ∑ j, term a b i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, term a b i j := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, term a b i j :=
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, term a b i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    hilbertDisagreement prediction =
        c * ∑ a, ∑ b, ‖prediction a - prediction b‖ := by
      unfold hilbertDisagreement
      dsimp [c]
      ring
    _ ≤ c * ∑ a, ∑ b,
        (1 / 2 : ℝ) * ∑ i, ∑ j, term a b i j :=
      mul_le_mul_of_nonneg_left hsum (by dsimp [c]; positivity)
    _ = c * (1 / 2 : ℝ) *
        ∑ a, ∑ b, ∑ i, ∑ j, term a b i j := by
      simp_rw [← Finset.mul_sum]
      ring
    _ = c * (1 / 2 : ℝ) *
        ∑ i, ∑ j, ∑ a, ∑ b, term a b i j := by rw [hexchange]
    _ = weightedHilbertTV routes.pathWeights prediction := by
      change c * (1 / 2 : ℝ) *
          (∑ i, ∑ j, ∑ a, ∑ b, term a b i j) =
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          (c * ∑ a, ∑ b,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0) *
              ‖prediction i - prediction j‖
      have hpoint (i j : Node) :
          c * (∑ a, ∑ b, term a b i j) =
            (c * ∑ a, ∑ b,
              if routes.UsesEdge a b i j then (1 : ℝ) else 0) *
                ‖prediction i - prediction j‖ := by
        dsimp only [term]
        rw [mul_assoc]
        simp_rw [Finset.sum_mul]
        simp only [ite_mul, one_mul, zero_mul]
      calc
        c * (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ a, ∑ b, term a b i j) =
            (1 / 2 : ℝ) * ∑ i, ∑ j,
              c * (∑ a, ∑ b, term a b i j) := by
          simp_rw [← Finset.mul_sum]
          ring
        _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
            (c * ∑ a, ∑ b,
              if routes.UsesEdge a b i j then (1 : ℝ) else 0) *
                ‖prediction i - prediction j‖ := by
          simp_rw [hpoint]

private def fullGraphWeights {Node : Type*} (graph : SimpleGraph Node) :
    EdgeWeights Node :=
  { weight := fun i j => if graph.Adj i j then 1 else 0
    symmetric := by
      intro i j
      rw [graph.adj_comm]
    nonnegative := by
      intro i j
      split_ifs <;> positivity
    diagonal := by
      intro i
      simp }

private lemma weightedHilbertTV_halfGraphWeights
    {Node H : Type*} [Fintype Node] [NormedAddCommGroup H]
    (graph : SimpleGraph Node) (prediction : Node → H) :
    weightedHilbertTV (halfGraphWeights graph) prediction =
      (1 / 2 : ℝ) * weightedHilbertTV (fullGraphWeights graph) prediction := by
  simp [weightedHilbertTV, halfGraphWeights, fullGraphWeights, Finset.mul_sum]

/-- Universal half-TV domination for Hilbert-valued profiles.

This alternative statement can be proved directly by routing every pair along
a spanning tree and using the norm triangle inequality, without Gaussian
projections.
-/
theorem universal_half_hilbertTV
    {Node H : Type*} [Fintype Node]
    [NormedAddCommGroup H]
    (graph : SimpleGraph Node) (hgraph : graph.Connected)
    (prediction : Node → H) :
    hilbertDisagreement prediction ≤
      (1 / 2 : ℝ) *
        weightedHilbertTV
          { weight := fun i j => if graph.Adj i j then 1 else 0
            symmetric := by
              intro i j
              rw [graph.adj_comm]
            nonnegative := by
              intro i j
              split_ifs <;> positivity
            diagonal := by
              intro i
              simp }
          prediction := by
  classical
  change hilbertDisagreement prediction ≤
    (1 / 2 : ℝ) * weightedHilbertTV (fullGraphWeights graph) prediction
  let : Nonempty Node := hgraph.nonempty
  obtain ⟨tree, htreeGraph, htree⟩ := hgraph.exists_isTree_le
  let routes := treePathSystem htree
  have hhalfSupported : (halfGraphWeights tree).SupportedOn tree := by
    intro i j hij
    by_cases h : tree.Adj i j
    · exact h
    · simp [EdgeWeights.supportGraph, halfGraphWeights, h, tree.adj_comm] at hij
  have hweight (i j : Node) :
      routes.pathWeights i j ≤ halfGraphWeights graph i j := by
    calc
      routes.pathWeights i j ≤ halfGraphWeights tree i j := by
        exact tree_pathWeights_componentwise_minimal tree htree
          (halfGraphWeights tree)
          ⟨hhalfSupported, halfGraphWeights_admissible tree htree.connected (Fintype.card_pos_iff.mpr inferInstance)⟩ i j
      _ ≤ halfGraphWeights graph i j := by
        by_cases hij : tree.Adj i j
        · simp [halfGraphWeights, hij, htreeGraph hij]
        · simpa [halfGraphWeights, hij] using
            (halfGraphWeights graph).nonnegative i j
  have htv : weightedHilbertTV routes.pathWeights prediction ≤
      weightedHilbertTV (halfGraphWeights graph) prediction := by
    unfold weightedHilbertTV
    gcongr with i _ j _
    exact hweight i j
  calc
    hilbertDisagreement prediction ≤
        weightedHilbertTV routes.pathWeights prediction :=
      hilbertDisagreement_le_pathWeights routes prediction
    _ ≤ weightedHilbertTV (halfGraphWeights graph) prediction := htv
    _ = (1 / 2 : ℝ) *
        weightedHilbertTV (fullGraphWeights graph) prediction :=
      weightedHilbertTV_halfGraphWeights graph prediction

end

end ComparatorAdaptiveNetworkRegret
