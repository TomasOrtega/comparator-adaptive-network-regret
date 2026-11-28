import ComparatorAdaptiveNetworkRegret.Graph
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

open scoped BigOperators

namespace ComparatorAdaptiveNetworkRegret

private lemma abs_realSign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma realSign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, abs_of_pos hx]

/-!
# Edge corrections and black-box transfer

This module states the scalar wrapper and transfer results from Section
`sec:reduction` of `paper/main.tex`.  Edge weights are the orientation-free
symmetric matrices from `Graph.lean`.  The checked proofs expose every
algebraic intermediate needed by the paper argument.
-/

/-- The total undirected edge mass of `β`.

Paper Section `sec:kt-analysis`, average local scale.  The factor
`1/2` removes the double counting in the symmetric matrix representation.
-/
noncomputable def totalEdgeMass {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, β i j

/-- The normalized incident load `κ_i = N ∑_j β_{ij}`.

Paper Section `sec:reduction`, local incident loads and normalization scales.
-/
def incidentLoad {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (i : Node) : ℝ :=
  (nodeCount Node : ℝ) * ∑ j, β i j

theorem incidentLoad_nonneg {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (i : Node) : 0 ≤ incidentLoad β i :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => β.nonnegative i j)

/-- The nodewise normalization scale `λ_i = G (1 + κ_i)`.

Paper Section `sec:reduction`, local incident loads and normalization scales.
-/
def localScale {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) (i : Node) : ℝ :=
  gradientBound * (1 + incidentLoad β i)

/-- Every wrapper normalization scale is positive when `G > 0`.

Paper Section `sec:reduction`, normalization scales.
-/
lemma localScale_pos
    {Node : Type*} [Fintype Node] (gradientBound : ℝ)
    (hgradientBound : 0 < gradientBound) (β : EdgeWeights Node) (i : Node) :
    0 < localScale gradientBound β i :=
  mul_pos hgradientBound (add_pos_of_pos_of_nonneg zero_lt_one (incidentLoad_nonneg β i))

/-- The average nodewise scale `N⁻¹ ∑_i λ_i`.

Paper Section `sec:kt-analysis`, average local scale.
-/
noncomputable def averageLocalScale {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) : ℝ :=
  average (localScale gradientBound β)

/-- A base learner action rescaled into the played network prediction.

Paper Algorithm `alg:local`.
-/
noncomputable def playedAction {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (action : Node → ℝ) (i : Node) : ℝ :=
  action i / localScale gradientBound β i

/-- The orientation-free weighted edge-sign correction at node `i`.

Paper Section `sec:reduction`, local correction.  In the symmetric
matrix representation, the endpoint contribution of `{i,j}` is
`G N β i j sign (x i - x j)`.  Swapping the endpoints negates the sign, so
the definition does not depend on an incidence orientation.
-/
noncomputable def signCorrection {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → ℝ) (i : Node) : ℝ :=
  gradientBound * (nodeCount Node : ℝ) *
    ∑ j, β i j * Real.sign (prediction i - prediction j)

/-- The augmented local feedback `g_i + c_i` before normalization.

Paper Algorithm `alg:local`, normalized augmented feedback.
-/
noncomputable def augmentedFeedback {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction subgradient : Node → ℝ) (i : Node) : ℝ :=
  subgradient i + signCorrection gradientBound β prediction i

/-- The unit-scale feedback `z_i = (g_i + c_i) / λ_i` sent to the base learner.

Paper Algorithm `alg:local`, normalized augmented feedback.
-/
noncomputable def normalizedFeedback {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction subgradient : Node → ℝ) (i : Node) : ℝ :=
  augmentedFeedback gradientBound β prediction subgradient i /
    localScale gradientBound β i

/-- Feedback normalized by scales from `scaleWeights`, while the current
correction uses possibly different `correctionWeights`.

Supplementary fixed-scale extension.  Separating the two weight systems
lets one envelope scale normalize time-varying corrections.
-/
noncomputable def normalizedFeedbackWithScaleWeights
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (scaleWeights correctionWeights : EdgeWeights Node)
    (prediction subgradient : Node → ℝ) (i : Node) : ℝ :=
  augmentedFeedback gradientBound correctionWeights prediction subgradient i /
    localScale gradientBound scaleWeights i

/-- Admissible edge weights using only the game's communication edges. -/
structure EdgeCorrection {Node : Type*} [Fintype Node] (game : OnlineLearningGame Node) where
  /-- Nonnegative, symmetric capacities assigned to node pairs. -/
  weights : EdgeWeights Node
  /-- Positive-weight pairs are available communication links. -/
  supported : weights.SupportedOn game.graph
  /-- Every cut carries at least its complete-graph demand. -/
  admissible : weights.Admissible

namespace EdgeCorrection

variable {Node Time : Type*} [Fintype Node] {game : OnlineLearningGame Node}

noncomputable def scale (correction : EdgeCorrection game) : Node → ℝ :=
  localScale game.gradientBound correction.weights

noncomputable def averageScale (correction : EdgeCorrection game) : ℝ :=
  average correction.scale

/-- Recover the private action `a = λ x` from the prediction played in the game. -/
noncomputable def action (correction : EdgeCorrection game) (play : game.Play Time)
    (t : Time) (i : Node) : ℝ :=
  correction.scale i * play.prediction t i

noncomputable def feedback (correction : EdgeCorrection game) (play : game.Play Time)
    (t : Time) : Node → ℝ :=
  normalizedFeedback game.gradientBound correction.weights
    (play.prediction t) (play.subgradient t)

/-- The local learners' realized guarantees on the wrapper's actions and feedback. -/
def HasRegretBounds [Fintype Time] (correction : EdgeCorrection game)
    (play : game.Play Time) (bound : Node → ℝ → ℝ) : Prop :=
  ∀ i, RealizedRegretBound (fun t => correction.action play t i)
    (fun t => correction.feedback play t i) (bound i)

/-- The wrapper uses these causal base learners at every node. -/
def Follows {T : ℕ} (correction : EdgeCorrection game) (play : game.Play (Fin T))
    (learner : Node → OnlineLinearLearner) : Prop :=
  ∀ i, (learner i).Follows (fun t => correction.action play t i)
    (fun t => correction.feedback play t i)

end EdgeCorrection

/-- The average local scale is controlled exactly by total undirected mass.

Paper Section `sec:kt-analysis`, average local scale.  Expand the finite
average, sum `κ_i = N ∑_j β_{ij}`, and use that `totalEdgeMass` is half of the
ordered double sum.
-/
theorem averageLocalScale_eq_totalEdgeMass
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) :
    averageLocalScale gradientBound β =
      gradientBound * (1 + 2 * totalEdgeMass β) := by
  classical
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Node ≠ 0)
  simp only [averageLocalScale, average, localScale, incidentLoad, totalEdgeMass]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, nodeCount]
  field_simp [hn]

/-- The correction has zero sum across nodes.

Paper Lemma `lem:correction-identities`.  Pair the ordered
terms `(i,j)` and `(j,i)`, use symmetry of `β`, and use oddness of `sign`.
-/
theorem signCorrection_sum_eq_zero
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → ℝ) :
    ∑ i, signCorrection gradientBound β prediction i = 0 := by
  classical
  simp only [signCorrection, ← Finset.mul_sum]
  suffices h : (∑ i, ∑ j, β i j * Real.sign (prediction i - prediction j)) = 0 by
    simp [h]
  let S := ∑ i, ∑ j, β i j * Real.sign (prediction i - prediction j)
  have hneg : S = -S := by
    calc
      S = ∑ j, ∑ i, β i j * Real.sign (prediction i - prediction j) := by
        rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, -(β j i * Real.sign (prediction j - prediction i)) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [β.symmetric]
        rw [show prediction i - prediction j = -(prediction j - prediction i) by ring,
          Real.sign_neg]
        ring
      _ = -S := by simp [S]
  linarith

/-- Pair endpoint contributions against an arbitrary profile. -/
theorem signCorrection_pairing
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) (prediction direction : Node → ℝ) :
    average (fun i => signCorrection gradientBound β prediction i * direction i) =
      gradientBound * ((1 / 2 : ℝ) * ∑ i, ∑ j,
        β i j * Real.sign (prediction i - prediction j) * (direction i - direction j)) := by
  classical
  have hn : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast Fintype.card_pos
  let S := ∑ i, ∑ j, β i j * Real.sign (prediction i - prediction j) * direction i
  have hswap : S =
      ∑ i, ∑ j, -(β i j * Real.sign (prediction i - prediction j) * direction j) := by
    calc
      S = ∑ j, ∑ i, β i j * Real.sign (prediction i - prediction j) * direction i := by
        rw [Finset.sum_comm]
      _ = ∑ j, ∑ i,
          -(β j i * Real.sign (prediction j - prediction i) * direction i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [β.symmetric]
        rw [show prediction i - prediction j = -(prediction j - prediction i) by ring,
          Real.sign_neg]
        ring
      _ = ∑ i, ∑ j,
          -(β i j * Real.sign (prediction i - prediction j) * direction j) := rfl
  have hpair : 2 * S = ∑ i, ∑ j,
      β i j * Real.sign (prediction i - prediction j) * (direction i - direction j) := by
    calc
      2 * S = S + S := by ring
      _ = ∑ i, ∑ j,
          (β i j * Real.sign (prediction i - prediction j) * direction i -
            β i j * Real.sign (prediction i - prediction j) * direction j) := by
        nth_rewrite 2 [hswap]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ j,
          β i j * Real.sign (prediction i - prediction j) * (direction i - direction j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hsum : (∑ i, signCorrection gradientBound β prediction i * direction i) =
      gradientBound * (nodeCount Node : ℝ) * S := by
    dsimp [signCorrection, S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul]
    ring
  have hS : S = (1 / 2 : ℝ) * ∑ i, ∑ j,
      β i j * Real.sign (prediction i - prediction j) * (direction i - direction j) := by
    linarith [hpair]
  rw [average, hsum, hS]
  field_simp [ne_of_gt hn]

/-- Paper Lemma `lem:correction-identities`: pairing edges pays exactly TV. -/
theorem signCorrection_payment
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction : Node → ℝ) (comparator : ℝ) :
    average (fun i =>
      signCorrection gradientBound β prediction i *
        (prediction i - comparator)) =
      gradientBound * weightedTV β prediction := by
  rw [signCorrection_pairing, weightedTV]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (prediction i - comparator) - (prediction j - comparator) =
    prediction i - prediction j by ring, mul_assoc, realSign_mul_self]

/-- The correction at one profile is bounded by the TV of every test profile. -/
theorem signCorrection_le_weightedTV
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (β : EdgeWeights Node) (prediction direction : Node → ℝ) :
    average (fun i => signCorrection gradientBound β prediction i * direction i) ≤
      gradientBound * weightedTV β direction := by
  rw [signCorrection_pairing, weightedTV]
  apply mul_le_mul_of_nonneg_left _ hgradientBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (β.nonnegative i j)
  calc
    Real.sign (prediction i - prediction j) * (direction i - direction j) ≤
        |Real.sign (prediction i - prediction j) * (direction i - direction j)| :=
      le_abs_self _
    _ = |Real.sign (prediction i - prediction j)| * |direction i - direction j| :=
      abs_mul _ _
    _ ≤ |direction i - direction j| :=
      mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le_one _)

/-- A node correction is bounded by `G κ_i`.

Paper Lemma `lem:correction-identities`.  Apply the triangle
inequality to the incident sum, use `|sign r| ≤ 1`, and use nonnegativity of
the edge weights.
-/
theorem abs_signCorrection_le
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (β : EdgeWeights Node) (prediction : Node → ℝ) (i : Node) :
    |signCorrection gradientBound β prediction i| ≤
      gradientBound * incidentLoad β i := by
  classical
  have hn : 0 ≤ (nodeCount Node : ℝ) := by positivity
  have hsum :
      |∑ j, β i j * Real.sign (prediction i - prediction j)| ≤ ∑ j, β i j := calc
    _ ≤ ∑ j, |β i j * Real.sign (prediction i - prediction j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, β i j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (β.nonnegative i j)]
      exact mul_le_of_le_one_right (β.nonnegative i j)
        (abs_realSign_le_one (prediction i - prediction j))
  rw [signCorrection, abs_mul, abs_mul, abs_of_nonneg hgradientBound,
    abs_of_nonneg hn, incidentLoad]
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hn) hgradientBound

/-- Local normalization puts every augmented feedback in `[-1,1]`.

Paper Lemma `lem:correction-identities`.  Combine
`|g_i| ≤ G` with `abs_signCorrection_le`, then divide by the positive scale
`G (1 + κ_i)`.
-/
theorem abs_normalizedFeedback_le_one
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (hgradientBound : 0 < gradientBound)
    (β : EdgeWeights Node) (prediction subgradient : Node → ℝ)
    (hsubgradient : ∀ i, |subgradient i| ≤ gradientBound) (i : Node) :
    |normalizedFeedback gradientBound β prediction subgradient i| ≤ 1 := by
  have hscale := localScale_pos gradientBound hgradientBound β i
  have haug : |augmentedFeedback gradientBound β prediction subgradient i| ≤
      localScale gradientBound β i := calc
    _ ≤ |subgradient i| + |signCorrection gradientBound β prediction i| := abs_add_le _ _
    _ ≤ gradientBound + gradientBound * incidentLoad β i :=
      add_le_add (hsubgradient i)
        (abs_signCorrection_le gradientBound hgradientBound.le β prediction i)
    _ = localScale gradientBound β i := by rw [localScale]; ring
  rw [normalizedFeedback, abs_div, abs_of_pos hscale]
  exact (div_le_one hscale).2 haug

/-- The same unit-feedback conclusion with fixed envelope scales and
time-varying correction weights.

Supplementary fixed-scale extension.  The load
domination hypothesis is exactly what lets the fixed scale absorb the current
correction.
-/
theorem abs_normalizedFeedbackWithScaleWeights_le_one
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (hgradientBound : 0 < gradientBound)
    (scaleWeights correctionWeights : EdgeWeights Node)
    (hload : ∀ i, incidentLoad correctionWeights i ≤ incidentLoad scaleWeights i)
    (prediction subgradient : Node → ℝ)
    (hsubgradient : ∀ i, |subgradient i| ≤ gradientBound) (i : Node) :
    |normalizedFeedbackWithScaleWeights gradientBound scaleWeights
      correctionWeights prediction subgradient i| ≤ 1 := by
  have hscale := localScale_pos gradientBound hgradientBound scaleWeights i
  have haug :
      |augmentedFeedback gradientBound correctionWeights prediction subgradient i| ≤
        localScale gradientBound scaleWeights i := calc
    _ ≤ |subgradient i| +
        |signCorrection gradientBound correctionWeights prediction i| := abs_add_le _ _
    _ ≤ gradientBound + gradientBound * incidentLoad correctionWeights i :=
      add_le_add (hsubgradient i)
        (abs_signCorrection_le gradientBound hgradientBound.le correctionWeights prediction i)
    _ ≤ gradientBound + gradientBound * incidentLoad scaleWeights i := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (hload i) hgradientBound.le) gradientBound
    _ = localScale gradientBound scaleWeights i := by rw [localScale]; ring
  rw [normalizedFeedbackWithScaleWeights, abs_div, abs_of_pos hscale]
  exact (div_le_one hscale).2 haug

namespace EdgeCorrection

variable {Node Time : Type*} [Fintype Node] {game : OnlineLearningGame Node}

theorem scale_pos (correction : EdgeCorrection game) (i : Node) :
    0 < correction.scale i :=
  localScale_pos _ game.gradientBound_pos correction.weights i

/-- Rescaling the private action recovers the played prediction. -/
theorem playedAction_eq (correction : EdgeCorrection game) (play : game.Play Time)
    (t : Time) :
    playedAction game.gradientBound correction.weights (correction.action play t) =
      play.prediction t := by
  funext i
  exact mul_div_cancel_left₀ _ (correction.scale_pos i).ne'

theorem feedback_bounded (correction : EdgeCorrection game) (play : game.Play Time)
    (t : Time) (i : Node) : |correction.feedback play t i| ≤ 1 :=
  abs_normalizedFeedback_le_one game.gradientBound game.gradientBound_pos
    correction.weights (play.prediction t) (play.subgradient t) (play.subgradient_bound t) i

end EdgeCorrection

/-- The convex loss with a graph-TV penalty in the proof of `thm:main`. -/
noncomputable def penalizedLoss {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) (loss : Node → ℝ → ℝ)
    (prediction : Node → ℝ) : ℝ :=
  average (fun i => loss i (prediction i)) + gradientBound * weightedTV β prediction

@[simp] theorem penalizedLoss_consensus {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) (loss : Node → ℝ → ℝ) (u : ℝ) :
    penalizedLoss gradientBound β loss (fun _ => u) = average (fun i => loss i u) := by
  simp [penalizedLoss, weightedTV]

/-- The augmented feedback divided by `N` is a subgradient of the penalized loss. -/
theorem penalizedLoss_subgradient
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) (β : EdgeWeights Node)
    (loss : Node → ℝ → ℝ) (prediction subgradient : Node → ℝ)
    (horacle : ∀ i, IsSubgradientAt (loss i) (subgradient i) (prediction i))
    (target : Node → ℝ) :
    penalizedLoss gradientBound β loss prediction +
        average (fun i => augmentedFeedback gradientBound β prediction subgradient i *
          (target i - prediction i)) ≤
      penalizedLoss gradientBound β loss target := by
  have hlocal := average_mono fun i => horacle i (target i)
  have htest := signCorrection_le_weightedTV gradientBound hgradientBound β prediction target
  have hpayment := signCorrection_payment gradientBound β prediction 0
  have hlinear : average (fun i =>
      augmentedFeedback gradientBound β prediction subgradient i * (target i - prediction i)) =
      average (fun i => subgradient i * (target i - prediction i)) +
        average (fun i => signCorrection gradientBound β prediction i * target i) -
          average (fun i => signCorrection gradientBound β prediction i * prediction i) := by
    simp only [augmentedFeedback, average, add_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  simp only [average, Finset.sum_add_distrib, add_div] at hlocal
  simp only [sub_zero] at hpayment
  rw [hlinear, hpayment]
  dsimp only [penalizedLoss, average] at *
  linarith

/-- Admissibility bounds cross-evaluated regret by the penalized loss difference. -/
theorem network_le_penalizedLoss
    {Node Time : Type*} [Fintype Node] [Nonempty Node]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) (t : Time) (u : ℝ) :
    play.roundRegret t u ≤
      penalizedLoss game.gradientBound correction.weights (play.loss t) (play.prediction t) -
        penalizedLoss game.gradientBound correction.weights (play.loss t) (fun _ => u) := by
  have htv := (cut_characterization correction.weights).mp
    correction.admissible (play.prediction t)
  calc
    _ ≤ average (fun i => play.loss t i (play.prediction t i) - play.loss t i u) +
        game.gradientBound * completeDisagreement (play.prediction t) :=
      network_diagonal_bound play t u
    _ ≤ average (fun i => play.loss t i (play.prediction t i) - play.loss t i u) +
        game.gradientBound * weightedTV correction.weights (play.prediction t) :=
      add_le_add_right (mul_le_mul_of_nonneg_left htv game.gradientBound_pos.le) _
    _ = _ := by
      rw [penalizedLoss_consensus]
      simp only [penalizedLoss, average, Finset.sum_sub_distrib]
      ring

/-- The augmented feedback supports the penalized loss against a common comparator. -/
theorem penalizedLoss_le_augmentedFeedback
    {Node Time : Type*} [Fintype Node] [Nonempty Node]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) (t : Time) (u : ℝ) :
    penalizedLoss game.gradientBound correction.weights (play.loss t) (play.prediction t) -
        penalizedLoss game.gradientBound correction.weights (play.loss t) (fun _ => u) ≤
      average (fun i => augmentedFeedback game.gradientBound correction.weights
        (play.prediction t) (play.subgradient t) i * (play.prediction t i - u)) := by
  have hsupport := penalizedLoss_subgradient game.gradientBound game.gradientBound_pos.le
    correction.weights (play.loss t) (play.prediction t) (play.subgradient t)
    (play.oracle_valid t) (fun _ => u)
  have hneg : average (fun i => augmentedFeedback game.gradientBound correction.weights
      (play.prediction t) (play.subgradient t) i * (u - play.prediction t i)) =
      -average (fun i => augmentedFeedback game.gradientBound correction.weights
        (play.prediction t) (play.subgradient t) i * (play.prediction t i - u)) := by
    simp only [average]
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hneg] at hsupport
  linarith

/-- Paper equation `eq:one-round-reduction`: the penalized loss transfers
network regret to augmented linear regret. -/
theorem oneRoundNetworkToLinearReduction
    {Node Time : Type*} [Fintype Node] [Nonempty Node]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) (t : Time) (u : ℝ) :
    play.roundRegret t u ≤ average (fun i =>
      augmentedFeedback game.gradientBound correction.weights
        (play.prediction t) (play.subgradient t) i * (play.prediction t i - u)) :=
  (network_le_penalizedLoss correction play t u).trans
    (penalizedLoss_le_augmentedFeedback correction play t u)

/-- Paper equation `eq:one-round-reduction`: normalization rescales the comparator. -/
theorem normalizedFeedback_identity
    {Node Time : Type*} [Fintype Node]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) (t : Time) (u : ℝ) :
    average (fun i => augmentedFeedback game.gradientBound correction.weights
      (play.prediction t) (play.subgradient t) i * (play.prediction t i - u)) =
    average (fun i => correction.feedback play t i *
      (correction.action play t i - correction.scale i * u)) := by
  congr 1
  funext i
  dsimp [EdgeCorrection.feedback, EdgeCorrection.action, normalizedFeedback]
  have hscale := (correction.scale_pos i).ne'
  change _ = _ / correction.scale i * (correction.scale i * _ - correction.scale i * u)
  field_simp

/-- Paper Theorem `thm:main`: network regret is at most the average local
regret bound at the nodewise rescaled comparator. -/
theorem blackBoxNodewiseTransfer
    {Node Time : Type*} [Fintype Node] [Nonempty Node] [Fintype Time]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) {bound : Node → ℝ → ℝ}
    (hbase : correction.HasRegretBounds play bound) (u : ℝ) :
    play.regret u ≤ average (fun i => bound i (correction.scale i * u)) := by
  calc
    play.regret u ≤ ∑ t, average (fun i => correction.feedback play t i *
        (correction.action play t i - correction.scale i * u)) := by
      apply Finset.sum_le_sum
      intro t _
      exact (oneRoundNetworkToLinearReduction correction play t u).trans_eq
        (normalizedFeedback_identity correction play t u)
    _ = average (fun i => ∑ t, correction.feedback play t i *
        (correction.action play t i - correction.scale i * u)) := sum_average _
    _ ≤ _ := average_mono fun i => hbase i _

/-- The transfer theorem applied to causal learners, with the unit-feedback
premise discharged by the correction. -/
theorem onlineLearnerTransfer
    {Node : Type*} [Fintype Node] [Nonempty Node] {T : ℕ}
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play (Fin T)) (learner : Node → OnlineLinearLearner)
    (hfollows : correction.Follows play learner) (u : ℝ) :
    play.regret u ≤ average (fun i =>
      (learner i).bound (fun t => correction.feedback play t i) (correction.scale i * u)) :=
  blackBoxNodewiseTransfer correction play
    (fun i => (learner i).realizedRegretBound (hfollows i)
      (fun t => correction.feedback_bounded play t i)) u

/-- Weight `1/2` on each communication edge needs no topology preprocessing. -/
noncomputable def EdgeCorrection.universalHalf
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (game : OnlineLearningGame Node) (connected : game.graph.Connected) :
    EdgeCorrection game where
  weights := halfGraphWeights game.graph
  supported := by
    intro i j hij
    by_contra h
    simp [EdgeWeights.supportGraph, halfGraphWeights, h, game.graph.adj_comm] at hij
  admissible := (cut_characterization (halfGraphWeights game.graph)).mpr fun prediction => by
    rw [weightedTV_halfGraphWeights]
    exact universal_half_tv game.graph connected prediction

/-- Paper Corollary `cor:universal-half-bound`. -/
theorem universalHalfTransfer
    {Node Time : Type*} [Fintype Node] [Nonempty Node] [Fintype Time]
    {game : OnlineLearningGame Node} (connected : game.graph.Connected)
    (play : game.Play Time) {bound : Node → ℝ → ℝ}
    (hbase : (EdgeCorrection.universalHalf game connected).HasRegretBounds play bound)
    (u : ℝ) :
    play.regret u ≤ average (fun i =>
      bound i ((EdgeCorrection.universalHalf game connected).scale i * u)) :=
  blackBoxNodewiseTransfer _ play hbase u

/-- Complete two-node specialization of the universal half-edge correction.

Specialization of paper Lemma `lem:correction-identities`.  The first two
conjuncts are the displayed correction vector, the next two give both local
scales, and the last is the exact common-comparator payment.
-/
theorem twoNode_halfCorrection_specialization
    (gradientBound : ℝ) (prediction : Fin 2 → ℝ) (comparator : ℝ) :
    signCorrection gradientBound
        (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) prediction 0 =
        gradientBound * Real.sign (prediction 0 - prediction 1) ∧
      signCorrection gradientBound
        (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) prediction 1 =
        -(gradientBound * Real.sign (prediction 0 - prediction 1)) ∧
      localScale gradientBound
        (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) 0 = 2 * gradientBound ∧
      localScale gradientBound
        (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) 1 = 2 * gradientBound ∧
      average (fun i =>
        signCorrection gradientBound
          (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) prediction i *
            (prediction i - comparator)) =
        gradientBound * completeDisagreement prediction := by
  have hzero :
      signCorrection gradientBound
          (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) prediction 0 =
        gradientBound * Real.sign (prediction 0 - prediction 1) := by
    simp [signCorrection, halfGraphWeights, nodeCount]
    ring
  have hone :
      signCorrection gradientBound
          (halfGraphWeights (⊤ : SimpleGraph (Fin 2))) prediction 1 =
        -(gradientBound * Real.sign (prediction 0 - prediction 1)) := by
    simp [signCorrection, halfGraphWeights, nodeCount]
    rw [show prediction 1 - prediction 0 = -(prediction 0 - prediction 1) by ring,
      Real.sign_neg]
    ring
  refine ⟨hzero, hone, ?_, ?_, ?_⟩
  · simp [localScale, incidentLoad, halfGraphWeights, nodeCount]
    ring
  · simp [localScale, incidentLoad, halfGraphWeights, nodeCount]
    ring
  · rw [signCorrection_payment, weightedTV_halfGraphWeights,
      ← twoNode_half_tv_equality]

/-- A common envelope bounds heterogeneous learners after nodewise comparator rescaling. -/
theorem commonBaseEnvelope
    {Node Time : Type*} [Fintype Node] [Nonempty Node] [Fintype Time]
    {game : OnlineLearningGame Node} (correction : EdgeCorrection game)
    (play : game.Play Time) {bound : Node → ℝ → ℝ} {envelope : ℝ → ℝ}
    (hbase : correction.HasRegretBounds play bound)
    (henvelope : ∀ i v, bound i v ≤ envelope v) (u : ℝ) :
    play.regret u ≤ average (fun i => envelope (correction.scale i * u)) :=
  (blackBoxNodewiseTransfer correction play hbase u).trans
    (average_mono fun i => henvelope i _)

/-- One-sided sublinear growth, in the exact form needed for an upper regret
bound.

The use of an upper-growth condition is deliberate: regret itself can be
negative, so an upper bound tending to zero after division by the horizon does
not imply a two-sided limit for the regret sequence.
-/
def HasSublinearUpperGrowth (sequence : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
    sequence T ≤ ε * (T : ℝ)

/-- The sublinearity consequence after paper Theorem `thm:main`, allowing
different pointwise-sublinear envelopes at each node. -/
theorem nodewiseEnvelope_sublinearNetworkRegret
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (scale : Node → ℝ) (envelope : Node → ℕ → ℝ → ℝ)
    (regretByHorizon : ℕ → ℝ) (comparator : ℝ)
    (htransfer : ∀ T,
      regretByHorizon T ≤
        average (fun i => envelope i T (scale i * comparator)))
    (henvelope : ∀ (i : Node) (v : ℝ),
      HasSublinearUpperGrowth (fun T => envelope i T v)) :
    HasSublinearUpperGrowth regretByHorizon := by
  classical
  intro ε hε
  have hnode (i : Node) : ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      envelope i T (scale i * comparator) ≤ ε * (T : ℝ) :=
    henvelope i (scale i * comparator) ε hε
  choose threshold hthreshold using hnode
  refine ⟨∑ i, threshold i, ?_⟩
  intro T hT
  have hTi (i : Node) : threshold i ≤ T := by
    apply le_trans _ hT
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (threshold j)) (Finset.mem_univ i)
  calc
    regretByHorizon T ≤ average (fun i => envelope i T (scale i * comparator)) := htransfer T
    _ ≤ average (fun _ : Node => ε * (T : ℝ)) := by
      rw [average, average]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => hthreshold i T (hTi i)) (by positivity)
    _ = ε * (T : ℝ) := by
      have hn : (nodeCount Node : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card Node ≠ 0)
      simp [average, nodeCount]

/-- A common envelope specializes the nodewise sublinearity consequence. -/
theorem commonEnvelope_sublinearNetworkRegret
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (scale : Node → ℝ) (envelope : ℕ → ℝ → ℝ)
    (regretByHorizon : ℕ → ℝ) (comparator : ℝ)
    (htransfer : ∀ T,
      regretByHorizon T ≤ average (fun i => envelope T (scale i * comparator)))
    (henvelope : ∀ v : ℝ, HasSublinearUpperGrowth (fun T => envelope T v)) :
    HasSublinearUpperGrowth regretByHorizon :=
  nodewiseEnvelope_sublinearNetworkRegret scale (fun _ => envelope)
    regretByHorizon comparator htransfer (fun _ => henvelope)

/-- The augmented product-space loss is exactly the local linearized loss plus
the weighted-TV penalty.

Paper proof of Theorem `thm:main`. Expand augmented feedback and apply
`signCorrection_payment` with comparator zero.
-/
theorem exactPenaltyIdentity
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (β : EdgeWeights Node)
    (prediction subgradient : Node → ℝ) :
    average (fun i =>
      augmentedFeedback gradientBound β prediction subgradient i * prediction i) =
      average (fun i => subgradient i * prediction i) +
        gradientBound * weightedTV β prediction := by
  rw [← signCorrection_payment gradientBound β prediction 0]
  classical
  simp only [average, augmentedFeedback, sub_zero, add_mul, Finset.sum_add_distrib]
  ring

/-- Admissible corrections whose incident loads fit one fixed envelope. -/
structure TimeVaryingCorrection {Node : Type*} [Fintype Node]
    (game : OnlineLearningGame Node) (Time : Type*) where
  /-- One envelope fixes the comparator scales throughout the play. -/
  scaleWeights : EdgeWeights Node
  /-- Each round may choose different admissible communication weights. -/
  correction : Time → EdgeCorrection game
  /-- The envelope dominates every round's nodewise incident load. -/
  load_le : ∀ t i, incidentLoad (correction t).weights i ≤ incidentLoad scaleWeights i

namespace TimeVaryingCorrection

variable {Node Time : Type*} [Fintype Node] {game : OnlineLearningGame Node}

noncomputable def scale (wrapper : TimeVaryingCorrection game Time) : Node → ℝ :=
  localScale game.gradientBound wrapper.scaleWeights

noncomputable def action (wrapper : TimeVaryingCorrection game Time)
    (play : game.Play Time) (t : Time) (i : Node) : ℝ :=
  wrapper.scale i * play.prediction t i

noncomputable def feedback (wrapper : TimeVaryingCorrection game Time)
    (play : game.Play Time) (t : Time) : Node → ℝ :=
  normalizedFeedbackWithScaleWeights game.gradientBound wrapper.scaleWeights
    (wrapper.correction t).weights (play.prediction t) (play.subgradient t)

def HasRegretBounds [Fintype Time] (wrapper : TimeVaryingCorrection game Time)
    (play : game.Play Time) (bound : Node → ℝ → ℝ) : Prop :=
  ∀ i, RealizedRegretBound (fun t => wrapper.action play t i)
    (fun t => wrapper.feedback play t i) (bound i)

theorem feedback_bounded (wrapper : TimeVaryingCorrection game Time)
    (play : game.Play Time) (t : Time) (i : Node) :
    |wrapper.feedback play t i| ≤ 1 :=
  abs_normalizedFeedbackWithScaleWeights_le_one game.gradientBound game.gradientBound_pos
    wrapper.scaleWeights (wrapper.correction t).weights (wrapper.load_le t)
    (play.prediction t) (play.subgradient t) (play.subgradient_bound t) i

end TimeVaryingCorrection

/-- Time-varying admissible corrections preserve transfer when the comparator
scales stay fixed. -/
theorem fixedScaleTimeVaryingWeightsTransfer
    {Node Time : Type*} [Fintype Node] [Nonempty Node] [Fintype Time]
    {game : OnlineLearningGame Node} (wrapper : TimeVaryingCorrection game Time)
    (play : game.Play Time) {bound : Node → ℝ → ℝ}
    (hbase : wrapper.HasRegretBounds play bound) (u : ℝ) :
    play.regret u ≤ average (fun i => bound i (wrapper.scale i * u)) := by
  have hround (t : Time) : play.roundRegret t u ≤
      average (fun i => wrapper.feedback play t i *
        (wrapper.action play t i - wrapper.scale i * u)) := by
    refine (oneRoundNetworkToLinearReduction (wrapper.correction t) play t u).trans_eq ?_
    congr 1
    funext i
    have hscale : 0 < wrapper.scale i :=
      localScale_pos _ game.gradientBound_pos wrapper.scaleWeights i
    dsimp [TimeVaryingCorrection.feedback, TimeVaryingCorrection.action,
      normalizedFeedbackWithScaleWeights]
    change _ = _ / wrapper.scale i * (wrapper.scale i * _ - wrapper.scale i * u)
    field_simp
  calc
    play.regret u ≤ ∑ t, average (fun i => wrapper.feedback play t i *
        (wrapper.action play t i - wrapper.scale i * u)) :=
      Finset.sum_le_sum fun t _ => hround t
    _ = average (fun i => ∑ t, wrapper.feedback play t i *
        (wrapper.action play t i - wrapper.scale i * u)) := sum_average _
    _ ≤ _ := average_mono fun i => hbase i _

end ComparatorAdaptiveNetworkRegret
