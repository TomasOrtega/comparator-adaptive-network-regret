import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace ComparatorAdaptiveNetworkRegret

noncomputable section

/-!
# Losses and network regret

This module states the scalar, finite-node setup from `paper/main.tex`,
Section `sec:model`.  Nodes and rounds are arbitrary finite types: no theorem
depends on an enumeration of either type.
-/

/-- The number `N` of nodes, abstracted from a concrete `Fin N` indexing.

Paper Section `sec:model` (`V = [N]`, `N ≥ 1`).
-/
def nodeCount (Node : Type*) [Fintype Node] : ℕ :=
  Fintype.card Node

/-- The uniform finite average `(1 / N) * ∑ i, value i`.

For an empty indexing type this uses Lean's convention `0 / 0 = 0`.  Results
about a network assume `[Nonempty Node]`.
-/
def average {Node : Type*} [Fintype Node] (value : Node → ℝ) : ℝ :=
  (∑ i, value i) / (nodeCount Node : ℝ)

@[simp] theorem average_const {Node : Type*} [Fintype Node] [Nonempty Node] (c : ℝ) :
    average (fun _ : Node => c) = c := by
  simp [average, nodeCount]

/-- Complete ordered-pair disagreement.

Paper Section `sec:model`, complete all-pairs disagreement:
`D_N(x) = N⁻² ∑ i ∑ j |x i - x j|`.  Ordered pairs make this independent
of any ordering or orientation of the finite node type.
-/
def completeDisagreement {Node : Type*} [Fintype Node]
    (prediction : Node → ℝ) : ℝ :=
  (∑ i, ∑ j, |prediction i - prediction j|) /
    ((nodeCount Node : ℝ) ^ 2)

/-- `g` is a scalar subgradient of `loss` at `x`.

This is the supporting-line definition used by the local oracle in paper
equation `eq:local-subgradient`.  It is intentionally independent of
mathlib's filter-based derivative API.
-/
def IsSubgradientAt (loss : ℝ → ℝ) (g x : ℝ) : Prop :=
  ∀ y : ℝ, loss x + g * (y - x) ≤ loss y

/-- A finite convex loss whose every subgradient, at every point, has norm at
most `G`.

Paper Assumption `ass:gradient-bound`.
The global quantifiers are essential because network regret evaluates a local
loss at predictions played by other nodes.
-/
def UniformlyBoundedSubgradients (G : ℝ) (loss : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ loss ∧
    (∀ x : ℝ, ∃ g : ℝ, IsSubgradientAt loss g x) ∧
    ∀ (x g : ℝ), IsSubgradientAt loss g x → |g| ≤ G

/-- The one-kink loss witnessing that a bound on only the selected local
subgradient does not control cross-evaluation.

The global assumption in paper Section `sec:model` cannot be replaced by a
bound on selected local subgradients.
-/
def localGradientCounterexampleLoss (M : ℝ) : ℝ → ℝ :=
  fun x => M * max x 0

/-- A zero subgradient at the played point can coexist with an arbitrarily
large loss difference one unit away.

The global assumption in paper Section `sec:model` cannot be replaced by a
bound on selected local subgradients.  The proof rewrites
the loss as a nonnegative multiple of `max`, checks the supporting inequality
for slope zero at the origin, and simplifies the two displayed values.
-/
theorem local_gradient_bound_is_insufficient
    {M : ℝ} (hM : 0 < M) :
    ConvexOn ℝ Set.univ (localGradientCounterexampleLoss M) ∧
      IsSubgradientAt (localGradientCounterexampleLoss M) 0 0 ∧
      localGradientCounterexampleLoss M 1 -
        localGradientCounterexampleLoss M 0 = M := by
  refine ⟨?_, ?_, by simp [localGradientCounterexampleLoss]⟩
  · have hconvex : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) :=
      (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
    exact hconvex.smul hM.le
  · intro y
    simpa [localGradientCounterexampleLoss] using
      mul_nonneg hM.le (le_max_right y 0)

/-- One round of cross-evaluated network regret against a common comparator.

Paper Section `sec:model`, one-round network regret:
`N⁻² ∑ i ∑ j (loss j (prediction i) - loss j comparator)`.
-/
def networkRoundRegret {Node : Type*} [Fintype Node]
    (loss : Node → ℝ → ℝ) (prediction : Node → ℝ) (comparator : ℝ) : ℝ :=
  (∑ i, ∑ j, ((loss j) (prediction i) - (loss j) comparator)) /
    ((nodeCount Node : ℝ) ^ 2)

/-- Cumulative network regret on a finite trace of rounds.

Paper Section `sec:model`, cumulative network regret. A finite round type
generalizes an initial interval `Fin T` with the same finite sum.
-/
def networkRegret {Node Time : Type*} [Fintype Node] [Fintype Time]
    (loss : Time → Node → ℝ → ℝ) (prediction : Time → Node → ℝ)
    (comparator : ℝ) : ℝ :=
  ∑ t, networkRoundRegret (loss t) (prediction t) comparator

/-- A realized regret certificate for one bounded-feedback linear learner.

Paper Definition `def:base-learner`. This trace-level predicate deliberately records only the inequality that the
wrapper consumes; causality and the unit feedback bound belong to the
algorithm producing the trace.
-/
def RealizedRegretBound {Time : Type*} [Fintype Time]
    (action feedback : Time → ℝ) (bound : ℝ → ℝ) : Prop :=
  ∀ comparator : ℝ,
    ∑ t, feedback t * (action t - comparator) ≤ bound comparator

/-- The network online-learning game (paper Section `sec:model`).

In each round the nodes predict, the adversary chooses convex losses, and
local oracles return subgradients. The known positive bound applies globally.
Connectivity is needed only when constructing particular edge weights.
-/
structure OnlineLearningGame (Node : Type*) where
  /-- Available synchronous, undirected communication links. -/
  graph : SimpleGraph Node
  /-- The known global subgradient bound `G`. -/
  gradientBound : ℝ
  /-- Strict positivity permits nodewise normalization. -/
  gradientBound_pos : 0 < gradientBound

namespace OnlineLearningGame

/-- A realized play of the game, including valid losses and oracle responses.

The inequalities hold for every such play, including adaptive losses. A play
records outcomes; a causal learner is specified separately by its history API.
-/
structure Play {Node : Type*} (game : OnlineLearningGame Node) (Time : Type*) where
  /-- Decisions revealed before each round's losses are selected. -/
  prediction : Time → Node → ℝ
  /-- Local losses, evaluated at every node's prediction in network regret. -/
  loss : Time → Node → ℝ → ℝ
  /-- The one local oracle response observed at each node. -/
  subgradient : Time → Node → ℝ
  /-- The bound holds at every point, including other nodes' predictions. -/
  loss_valid : ∀ t i, UniformlyBoundedSubgradients game.gradientBound (loss t i)
  /-- Each response supports its local loss at its own played prediction. -/
  oracle_valid : ∀ t i, IsSubgradientAt (loss t i) (subgradient t i) (prediction t i)

namespace Play

variable {Node Time : Type*} {game : OnlineLearningGame Node}

noncomputable def roundRegret [Fintype Node] (play : game.Play Time)
    (t : Time) (u : ℝ) : ℝ :=
  networkRoundRegret (play.loss t) (play.prediction t) u

noncomputable def regret [Fintype Node] [Fintype Time] (play : game.Play Time)
    (u : ℝ) : ℝ :=
  networkRegret play.loss play.prediction u

theorem subgradient_bound (play : game.Play Time) (t : Time) (i : Node) :
    |play.subgradient t i| ≤ game.gradientBound :=
  (play.loss_valid t i).2.2 _ _ (play.oracle_valid t i)

end Play
end OnlineLearningGame

/-- A causal scalar learner with a realized bound on every unit-feedback trace.

`predict t` sees exactly the first `t` feedback values. The bound may depend
on the entire realized sequence, as in paper Definition `def:base-learner`.
-/
structure OnlineLinearLearner where
  /-- Prediction from the preceding feedback only. -/
  predict : (t : ℕ) → (Fin t → ℝ) → ℝ
  /-- A comparator envelope that may depend on the realized feedback. -/
  bound : {T : ℕ} → (Fin T → ℝ) → ℝ → ℝ
  /-- The paper's base guarantee for every bounded-feedback sequence. -/
  regret_le : ∀ {T : ℕ} (feedback : Fin T → ℝ), (∀ t, |feedback t| ≤ 1) →
    RealizedRegretBound
      (fun t => predict t.val (fun s => feedback ⟨s.val, lt_trans s.isLt t.isLt⟩))
      feedback (bound feedback)

namespace OnlineLinearLearner

/-- The actions are those prescribed by the learner on the preceding feedback. -/
def Follows (learner : OnlineLinearLearner) {T : ℕ}
    (action feedback : Fin T → ℝ) : Prop :=
  ∀ t, action t = learner.predict t.val
    (fun s => feedback ⟨s.val, lt_trans s.isLt t.isLt⟩)

theorem realizedRegretBound (learner : OnlineLinearLearner) {T : ℕ}
    {action feedback : Fin T → ℝ} (hfollows : learner.Follows action feedback)
    (hfeedback : ∀ t, |feedback t| ≤ 1) :
    RealizedRegretBound action feedback (learner.bound feedback) := by
  convert learner.regret_le feedback hfeedback using 1
  exact funext hfollows

end OnlineLinearLearner

theorem average_mono {Node : Type*} [Fintype Node] {f g : Node → ℝ}
    (h : ∀ i, f i ≤ g i) : average f ≤ average g := by
  classical
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem sum_average {Node Time : Type*} [Fintype Node] [Fintype Time]
    (f : Time → Node → ℝ) :
    (∑ t, average (f t)) = average (fun i => ∑ t, f t i) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Paper equation `eq:gradient-difference-bound`.

A finite convex scalar loss with globally `G`-bounded subgradients is
`G`-Lipschitz in the explicit absolute-value form needed for
cross-evaluation.  The proof chooses supporting slopes at both points,
uses the two subgradient inequalities, and combines the resulting one-sided
bounds.
-/
theorem subgradientBound_implies_lipschitz
    {G : ℝ} {loss : ℝ → ℝ}
    (hG : 0 ≤ G) (hloss : UniformlyBoundedSubgradients G loss) :
    ∀ x y : ℝ, |loss x - loss y| ≤ G * |x - y| := by
  intro x y
  obtain ⟨gx, hgx⟩ := hloss.2.1 x
  obtain ⟨gy, hgy⟩ := hloss.2.1 y
  have hgx_bound := hloss.2.2 x gx hgx
  have hgy_bound := hloss.2.2 y gy hgy
  have hxy := hgx y
  have hyx := hgy x
  rw [abs_le]
  constructor
  · have hdiff : loss y - loss x ≤ G * |x - y| := calc
      loss y - loss x ≤ gy * (y - x) := by linarith
      _ ≤ |gy * (y - x)| := le_abs_self _
      _ = |gy| * |x - y| := by rw [abs_mul, abs_sub_comm]
      _ ≤ G * |x - y| := mul_le_mul hgy_bound le_rfl (abs_nonneg _) hG
    linarith
  · calc
      loss x - loss y ≤ gx * (x - y) := by linarith
      _ ≤ |gx * (x - y)| := le_abs_self _
      _ = |gx| * |x - y| := by rw [abs_mul]
      _ ≤ G * |x - y| := mul_le_mul_of_nonneg_right hgx_bound (abs_nonneg _)

/-- Lipschitz control separates cross-evaluation from the diagonal local losses. -/
theorem network_diagonal_bound
    {Node Time : Type*} [Fintype Node] [Nonempty Node]
    {game : OnlineLearningGame Node} (play : game.Play Time) (t : Time) (comparator : ℝ) :
    play.roundRegret t comparator ≤
      average (fun i => play.loss t i (play.prediction t i) - play.loss t i comparator) +
        game.gradientBound * completeDisagreement (play.prediction t) := by
  let G := game.gradientBound
  let loss := play.loss t
  let prediction := play.prediction t
  have hG : 0 ≤ G := game.gradientBound_pos.le
  have hloss := play.loss_valid t
  change networkRoundRegret loss prediction comparator ≤
    average (fun i => loss i (prediction i) - loss i comparator) +
      G * completeDisagreement prediction
  classical
  have hn : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpoint (i j : Node) :
      loss j (prediction i) - loss j comparator ≤
        G * |prediction i - prediction j| +
          (loss j (prediction j) - loss j comparator) := by
    have hlip := subgradientBound_implies_lipschitz hG (hloss j)
      (prediction i) (prediction j)
    calc
      loss j (prediction i) - loss j comparator =
          (loss j (prediction i) - loss j (prediction j)) +
            (loss j (prediction j) - loss j comparator) := by ring
      _ ≤ |loss j (prediction i) - loss j (prediction j)| +
            (loss j (prediction j) - loss j comparator) := by
          exact add_le_add (le_abs_self _) le_rfl
      _ ≤ G * |prediction i - prediction j| +
            (loss j (prediction j) - loss j comparator) := by gcongr
  rw [networkRoundRegret, average, completeDisagreement]
  calc
    (∑ i, ∑ j, (loss j (prediction i) - loss j comparator)) /
          (nodeCount Node : ℝ) ^ 2 ≤
        (∑ i, ∑ j, (G * |prediction i - prediction j| +
          (loss j (prediction j) - loss j comparator))) /
          (nodeCount Node : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j)
        (by positivity)
    _ = (∑ i, (loss i (prediction i) - loss i comparator)) /
          (nodeCount Node : ℝ) +
        G * ((∑ i, ∑ j, |prediction i - prediction j|) /
          (nodeCount Node : ℝ) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, nodeCount,
        Finset.card_univ]
      field_simp [ne_of_gt hn]
      ring

/-- Paper equation `eq:network-linearization`.

Linearize the diagonal local losses in `network_diagonal_bound` using the
selected oracle subgradients.
-/
theorem network_linearization
    {Node Time : Type*} [Fintype Node] [Nonempty Node]
    {game : OnlineLearningGame Node} (play : game.Play Time) (t : Time) (comparator : ℝ) :
    play.roundRegret t comparator ≤
      average (fun i => play.subgradient t i * (play.prediction t i - comparator)) +
        game.gradientBound * completeDisagreement (play.prediction t) := by
  refine (network_diagonal_bound play t comparator).trans ?_
  apply add_le_add _ le_rfl
  apply average_mono
  intro i
  have hsub := play.oracle_valid t i comparator
  linarith

end

end ComparatorAdaptiveNetworkRegret
