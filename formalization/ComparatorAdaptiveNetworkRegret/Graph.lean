import ComparatorAdaptiveNetworkRegret.Core
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory

namespace ComparatorAdaptiveNetworkRegret

noncomputable section

universe u

/-!
# Orientation-free graph total variation

This module states Section `sec:reduction` of `paper/main.tex` with symmetric
matrix-valued edge weights.  Every undirected quantity is a half-sum over
ordered endpoint pairs, so no incidence-matrix orientation enters the API.
-/

/-- Nonnegative symmetric edge weights with zero diagonal.

The matrix representation is orientation-free.  Zero-weight pairs are absent
from the active support; positive-weight pairs form a simple graph.
-/
structure EdgeWeights (Node : Type*) where
  /-- Weight assigned to the unordered pair represented by `(i, j)`. -/
  weight : Node → Node → ℝ
  /-- Reversing an edge does not change its weight. -/
  symmetric : ∀ i j, weight i j = weight j i
  /-- Edge capacities are nonnegative. -/
  nonnegative : ∀ i j, 0 ≤ weight i j
  /-- Self-loops carry no capacity. -/
  diagonal : ∀ i, weight i i = 0

instance {Node : Type*} : CoeFun (EdgeWeights Node) (fun _ => Node → Node → ℝ) :=
  ⟨EdgeWeights.weight⟩

namespace EdgeWeights

/-- The simple graph formed by the positive-weight pairs of `β`. -/
def supportGraph {Node : Type*} (β : EdgeWeights Node) : SimpleGraph Node :=
  SimpleGraph.fromRel fun i j => 0 < β i j

/-- `β` communicates only along edges of `graph`.

The paper indexes `β` by undirected communication edges. The positive support
graph must be a subgraph of the communication graph.
-/
def SupportedOn {Node : Type*} (β : EdgeWeights Node)
    (graph : SimpleGraph Node) : Prop :=
  β.supportGraph ≤ graph

end EdgeWeights

/-- Weighted graph total variation, counted once per undirected pair.

Paper Section `sec:reduction`, weighted total variation.  Symmetry makes
`(1/2) * ∑ i ∑ j β i j |x i - x j|` equal to the usual sum over undirected
edges.
-/
def weightedTV {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (prediction : Node → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ i, ∑ j, β i j * |prediction i - prediction j|

/-- Ordinary unweighted total variation of a simple graph.

Paper Corollary `cor:universal-half-bound`.  This is an orientation-free
half-sum over ordered adjacent pairs.
-/
noncomputable def graphTV {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (prediction : Node → ℝ) : ℝ := by
  classical
  exact (1 / 2 : ℝ) *
    ∑ i, ∑ j, if graph.Adj i j then |prediction i - prediction j| else 0

/-- Capacity placed by `β` across a finite cut `cut`.

Paper Section `sec:reduction`, cut capacity. The endpoints lie on opposite
sides, so every crossing pair is counted exactly once.
-/
noncomputable def cutCapacity {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (cut : Finset Node) : ℝ := by
  classical
  exact ∑ i ∈ cut, ∑ j ∈ (Finset.univ.filter fun j => j ∉ cut), β i j

/-- Uniform complete-graph demand separated by a cut.

This is the right side of paper equation `eq:cut-domination`:
`2 |U| (N - |U|) / N²`.
-/
def cutDemand {Node : Type*} [Fintype Node] (cut : Finset Node) : ℝ :=
  (2 * (cut.card : ℝ) * ((nodeCount Node : ℝ) - (cut.card : ℝ))) /
    ((nodeCount Node : ℝ) ^ 2)

namespace EdgeWeights

/-- Cut domination from paper Definition `def:cut-certificate`.

Only nonempty proper cuts impose a condition.  Communication-graph support is
kept separate as `SupportedOn`, because the characterization itself depends
only on the positive weighted support.
-/
def Admissible {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) : Prop :=
  ∀ cut : Finset Node,
    cut.Nonempty → cut ≠ Finset.univ → cutDemand cut ≤ cutCapacity β cut

end EdgeWeights

/-- The indicator vector `1_cut` used for necessity in the cut theorem. -/
noncomputable def cutIndicator {Node : Type*}
    (cut : Finset Node) : Node → ℝ := by
  classical
  exact fun i => if i ∈ cut then 1 else 0

/-- Strict superlevel set used in the scalar layer-cake argument. -/
noncomputable def superlevel {Node : Type*} [Fintype Node]
    (prediction : Node → ℝ) (threshold : ℝ) : Finset Node := by
  classical
  exact Finset.univ.filter fun i => threshold < prediction i

private noncomputable def crossingIndicator {Node : Type*}
    (prediction : Node → ℝ) (i j : Node) (threshold : ℝ) : ℝ :=
  if prediction j ≤ threshold ∧ threshold < prediction i then 1 else 0

private lemma crossingIndicator_eq_intervalIndicator
    {Node : Type*} (prediction : Node → ℝ) (i j : Node) (threshold : ℝ) :
    crossingIndicator prediction i j threshold =
      (Set.Ico (prediction j) (prediction i)).indicator (fun _ => (1 : ℝ)) threshold := by
  simp [crossingIndicator, Set.indicator]

private lemma integrable_crossingIndicator
    {Node : Type*} (prediction : Node → ℝ) (i j : Node) :
    Integrable (crossingIndicator prediction i j) := by
  rw [funext fun threshold => crossingIndicator_eq_intervalIndicator prediction i j threshold]
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)

private lemma integral_crossingIndicator
    {Node : Type*} (prediction : Node → ℝ) (i j : Node) :
    (∫ threshold : ℝ, crossingIndicator prediction i j threshold) =
      max (prediction i - prediction j) 0 := by
  rw [funext fun threshold => crossingIndicator_eq_intervalIndicator prediction i j threshold,
    integral_indicator measurableSet_Ico, setIntegral_const]
  simp only [Measure.real, Real.volume_Ico, smul_eq_mul, mul_one]
  by_cases h : 0 ≤ prediction i - prediction j
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), ENNReal.toReal_zero,
      max_eq_right (le_of_not_ge h)]

private lemma cutCapacity_superlevel_eq_crossingSum
    {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (prediction : Node → ℝ) (threshold : ℝ) :
    cutCapacity β (superlevel prediction threshold) =
      ∑ i, ∑ j, β i j * crossingIndicator prediction i j threshold := by
  classical
  simp only [cutCapacity, superlevel, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : threshold < prediction i
  · simp [hi, crossingIndicator, and_comm]
  · simp [hi, crossingIndicator]

private lemma cutDemand_superlevel_eq_crossingSum
    {Node : Type*} [Fintype Node]
    (prediction : Node → ℝ) (threshold : ℝ) :
    cutDemand (superlevel prediction threshold) =
      (2 / (nodeCount Node : ℝ) ^ 2) *
        ∑ i, ∑ j, crossingIndicator prediction i j threshold := by
  classical
  let high := Finset.univ.filter fun i => threshold < prediction i
  let low := Finset.univ.filter fun i => prediction i ≤ threshold
  have hcards : high.card + low.card = Fintype.card Node := by
    simpa [high, low, not_lt] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Node))
        (fun i => threshold < prediction i))
  have hsum : (∑ i, ∑ j, crossingIndicator prediction i j threshold) =
      (high.card : ℝ) * (low.card : ℝ) := by
    calc
      (∑ i, ∑ j, crossingIndicator prediction i j threshold) =
          ∑ i, if threshold < prediction i then (low.card : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : threshold < prediction i
        · simp [crossingIndicator, hi, low]
        · simp [crossingIndicator, hi]
      _ = (high.card : ℝ) * (low.card : ℝ) := by
        rw [← Finset.sum_filter]
        simp [high]
  rw [hsum]
  have hcardsR : (high.card : ℝ) + (low.card : ℝ) = Fintype.card Node := by
    exact_mod_cast hcards
  change
    2 * (high.card : ℝ) * ((Fintype.card Node : ℝ) - (high.card : ℝ)) /
        (Fintype.card Node : ℝ) ^ 2 =
      2 / (Fintype.card Node : ℝ) ^ 2 *
        ((high.card : ℝ) * (low.card : ℝ))
  rw [show (Fintype.card Node : ℝ) - (high.card : ℝ) = low.card by linarith]
  ring

private lemma sum_abs_sub_eq_two_sum_posPart
    {Node : Type*} [Fintype Node] (prediction : Node → ℝ) :
    (∑ i, ∑ j, |prediction i - prediction j|) =
      2 * ∑ i, ∑ j, max (prediction i - prediction j) 0 := by
  classical
  have hab (i j : Node) :
      |prediction i - prediction j| =
        max (prediction i - prediction j) 0 +
          max (prediction j - prediction i) 0 := by
    simpa [max_comm, neg_sub] using
      (max_zero_add_max_neg_zero_eq_abs_self (prediction i - prediction j)).symm
  simp_rw [hab, Finset.sum_add_distrib]
  have hswap :
      (∑ i, ∑ j, max (prediction j - prediction i) 0) =
        ∑ i, ∑ j, max (prediction i - prediction j) 0 := by
    rw [Finset.sum_comm]
  rw [hswap]
  ring

private lemma weighted_sum_abs_sub_eq_two_sum_posPart
    {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (prediction : Node → ℝ) :
    (∑ i, ∑ j, β i j * |prediction i - prediction j|) =
      2 * ∑ i, ∑ j, β i j * max (prediction i - prediction j) 0 := by
  classical
  have hab (i j : Node) :
      β i j * |prediction i - prediction j| =
        β i j * max (prediction i - prediction j) 0 +
          β i j * max (prediction j - prediction i) 0 := by
    rw [← mul_add]
    congr 1
    simpa [max_comm, neg_sub] using
      (max_zero_add_max_neg_zero_eq_abs_self (prediction i - prediction j)).symm
  simp_rw [hab, Finset.sum_add_distrib]
  have hswap :
      (∑ i, ∑ j, β i j * max (prediction j - prediction i) 0) =
        ∑ i, ∑ j, β i j * max (prediction i - prediction j) 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [β.symmetric]
  rw [hswap]
  ring

private lemma cutIndicator_posPart_sum
    {Node : Type*} [Fintype Node] (cut : Finset Node) :
    (∑ i, ∑ j, max (cutIndicator cut i - cutIndicator cut j) 0) =
      (cut.card : ℝ) * ((Fintype.card Node : ℝ) - cut.card) := by
  classical
  let outside := Finset.univ.filter fun j => j ∉ cut
  have hcards : cut.card + outside.card = Fintype.card Node := by
    simpa [outside] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Node))
        (fun i => i ∈ cut))
  have hsum :
      (∑ i, ∑ j, max (cutIndicator cut i - cutIndicator cut j) 0) =
        (cut.card : ℝ) * (outside.card : ℝ) := by
    calc
      (∑ i, ∑ j, max (cutIndicator cut i - cutIndicator cut j) 0) =
          ∑ i, if i ∈ cut then (outside.card : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ cut
        · simp only [hi, ↓reduceIte]
          calc
            (∑ j, max (cutIndicator cut i - cutIndicator cut j) 0) =
                ∑ j, if j ∉ cut then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j ∈ cut <;> simp [cutIndicator, hi, hj]
            _ = (outside.card : ℝ) := by
              rw [← Finset.sum_filter]
              simp [outside]
        · simp only [hi, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j _
          by_cases hj : j ∈ cut <;> simp [cutIndicator, hi, hj]
      _ = (cut.card : ℝ) * (outside.card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
  rw [hsum]
  have hcardsR : (cut.card : ℝ) + (outside.card : ℝ) = Fintype.card Node := by
    exact_mod_cast hcards
  rw [show (Fintype.card Node : ℝ) - (cut.card : ℝ) = outside.card by linarith]

private lemma weighted_cutIndicator_posPart_sum
    {Node : Type*} [Fintype Node] (β : EdgeWeights Node) (cut : Finset Node) :
    (∑ i, ∑ j, β i j * max (cutIndicator cut i - cutIndicator cut j) 0) =
      cutCapacity β cut := by
  classical
  calc
    (∑ i, ∑ j, β i j * max (cutIndicator cut i - cutIndicator cut j) 0) =
        ∑ i, if i ∈ cut then ∑ j, if j ∉ cut then β i j else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ cut
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ cut <;> simp [cutIndicator, hi, hj]
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ cut <;> simp [cutIndicator, hi, hj]
    _ = cutCapacity β cut := by
      simp [cutCapacity, Finset.sum_filter]

/-- Complete disagreement of an indicator is exactly its cut demand.

This is the test-vector calculation in the necessity direction of paper
Lemma `lem:cut-characterization`.
-/
lemma completeDisagreement_cutIndicator
    {Node : Type*} [Fintype Node] (cut : Finset Node) :
    completeDisagreement (cutIndicator cut) = cutDemand cut := by
  rw [completeDisagreement, cutDemand, sum_abs_sub_eq_two_sum_posPart,
    cutIndicator_posPart_sum]
  simp [nodeCount]
  ring

/-- Name aligned with the indicator-vector proof step in the Blueprint. -/
lemma completeDisagreement_indicator
    {Node : Type*} [Fintype Node] (cut : Finset Node) :
    completeDisagreement (cutIndicator cut) = cutDemand cut :=
  completeDisagreement_cutIndicator cut

/-- Weighted TV of an indicator is exactly the weighted cut capacity.

Together with `completeDisagreement_cutIndicator`, this extracts every cut
constraint from pointwise TV domination.
-/
lemma weightedTV_cutIndicator
    {Node : Type*} [Fintype Node] (β : EdgeWeights Node) (cut : Finset Node) :
    weightedTV β (cutIndicator cut) = cutCapacity β cut := by
  rw [weightedTV, weighted_sum_abs_sub_eq_two_sum_posPart,
    weighted_cutIndicator_posPart_sum]
  ring

/-- Name aligned with the indicator-vector proof step in the Blueprint. -/
lemma weightedTV_indicator
    {Node : Type*} [Fintype Node] (β : EdgeWeights Node) (cut : Finset Node) :
    weightedTV β (cutIndicator cut) = cutCapacity β cut :=
  weightedTV_cutIndicator β cut

/-- The complete-cut coarea integrand is integrable. -/
theorem integrable_cutDemand_superlevel
    {Node : Type*} [Fintype Node] (prediction : Node → ℝ) :
    Integrable (fun threshold : ℝ =>
      cutDemand (superlevel prediction threshold)) := by
  rw [funext fun threshold => cutDemand_superlevel_eq_crossingSum prediction threshold]
  apply MeasureTheory.Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact integrable_crossingIndicator prediction i j

/-- The weighted-cut coarea integrand is integrable. -/
theorem integrable_cutCapacity_superlevel
    {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (prediction : Node → ℝ) :
    Integrable (fun threshold : ℝ =>
      cutCapacity β (superlevel prediction threshold)) := by
  rw [funext fun threshold =>
    cutCapacity_superlevel_eq_crossingSum β prediction threshold]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (integrable_crossingIndicator prediction i j).const_mul (β i j)

/-- Complete-graph coarea identity from the proof of `lem:cut-characterization`.

The Lebesgue integral is over all real thresholds; outside the finite range of
the coordinates both sides of the integrand vanish.  An alternative proof may avoid
measure theory by sorting the finitely many coordinate values and summing over
the resulting threshold intervals; the two formulations are algebraically
identical.
-/
lemma completeDisagreement_coarea
    {Node : Type*} [Fintype Node] (prediction : Node → ℝ) :
    completeDisagreement prediction =
      ∫ threshold : ℝ, cutDemand (superlevel prediction threshold) := by
  rw [funext fun threshold => cutDemand_superlevel_eq_crossingSum prediction threshold,
    integral_const_mul]
  have hint :
      (∫ threshold : ℝ, ∑ i, ∑ j, crossingIndicator prediction i j threshold) =
        ∑ i, ∑ j, max (prediction i - prediction j) 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        exact integral_crossingIndicator prediction i j
      · intro j _
        exact integrable_crossingIndicator prediction i j
    · intro i _
      exact integrable_finsetSum _ fun j _ => integrable_crossingIndicator prediction i j
  rw [hint, completeDisagreement, sum_abs_sub_eq_two_sum_posPart]
  ring

/-- Weighted graph coarea identity from the proof of `lem:cut-characterization`.

Each term `β i j * |x i - x j|` is the integral of the indicator that the
threshold separates its endpoints; the finite sums can then be interchanged
with the integral.
-/
lemma weightedTV_coarea
    {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (prediction : Node → ℝ) :
    weightedTV β prediction =
      ∫ threshold : ℝ, cutCapacity β (superlevel prediction threshold) := by
  rw [funext fun threshold =>
    cutCapacity_superlevel_eq_crossingSum β prediction threshold]
  have hint :
      (∫ threshold : ℝ,
          ∑ i, ∑ j, β i j * crossingIndicator prediction i j threshold) =
        ∑ i, ∑ j, β i j * max (prediction i - prediction j) 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, integral_crossingIndicator]
      · intro j _
        exact (integrable_crossingIndicator prediction i j).const_mul (β i j)
    · intro i _
      exact integrable_finsetSum _ fun j _ =>
        (integrable_crossingIndicator prediction i j).const_mul (β i j)
  rw [hint, weightedTV, weighted_sum_abs_sub_eq_two_sum_posPart]
  ring

/-- Exact cut characterization, paper Lemma `lem:cut-characterization`.

Necessity tests indicator vectors.  Sufficiency applies admissibility to every
strict superlevel set and integrates the pointwise cut inequality using the
two coarea identities above.
-/
theorem cut_characterization
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (β : EdgeWeights Node) :
    β.Admissible ↔
      ∀ prediction : Node → ℝ,
        completeDisagreement prediction ≤ weightedTV β prediction := by
  constructor
  · intro hβ prediction
    rw [completeDisagreement_coarea, weightedTV_coarea]
    apply integral_mono (integrable_cutDemand_superlevel prediction)
      (integrable_cutCapacity_superlevel β prediction)
    intro threshold
    let cut := superlevel prediction threshold
    change cutDemand cut ≤ cutCapacity β cut
    by_cases hnonempty : cut.Nonempty
    · by_cases hproper : cut = Finset.univ
      · rw [hproper]
        simp [cutDemand, cutCapacity, nodeCount]
      · exact hβ cut hnonempty hproper
    · have hempty : cut = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
      rw [hempty]
      simp [cutDemand, cutCapacity]
  · intro hdom cut _ _
    rw [← completeDisagreement_cutIndicator, ← weightedTV_cutIndicator]
    exact hdom (cutIndicator cut)

/-- The preprocessing-free choice assigning weight `1/2` to every graph edge.

Paper Section `sec:universal-weights`.  Nonedges and diagonal entries
receive zero weight.
-/
noncomputable def halfGraphWeights {Node : Type*}
    (graph : SimpleGraph Node) : EdgeWeights Node := by
  classical
  exact
    { weight := fun i j => if graph.Adj i j then (1 / 2 : ℝ) else 0
      symmetric := by
        intro i j
        rw [graph.adj_comm]
      nonnegative := by
        intro i j
        split_ifs <;> positivity
      diagonal := by
        intro i
        simp }

private lemma connected_exists_adj_crossing
    {Node : Type*} [Fintype Node] {graph : SimpleGraph Node}
    (hgraph : graph.Connected) (cut : Finset Node)
    (hnonempty : cut.Nonempty) (hproper : cut ≠ Finset.univ) :
    ∃ i ∈ cut, ∃ j ∉ cut, graph.Adj i j := by
  classical
  obtain ⟨u, hu⟩ := hnonempty
  have houtside : ∃ v, v ∉ cut := by
    by_contra h
    push Not at h
    exact hproper (Finset.eq_univ_of_forall h)
  obtain ⟨v, hv⟩ := houtside
  obtain ⟨p⟩ := hgraph u v
  induction p with
  | nil => exact (hv hu).elim
  | @cons u w v hadj p ih =>
      by_cases hw : w ∈ cut
      · exact ih hw hv
      · exact ⟨u, hu, w, hw, hadj⟩

/-- Connected graphs make the universal half-edge weights admissible.

This is the cut-level form of the universal half-TV inequality
`lem:universal-half-tv` in the paper: every nontrivial cut has an edge, and
its complete demand is at most `1/2`.
-/
theorem halfGraphWeights_admissible
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hgraph : graph.Connected)
    (hcard : 1 ≤ nodeCount Node) :
    (halfGraphWeights graph).Admissible := by
  classical
  intro cut hnonempty hproper
  obtain ⟨i, hi, j, hj, hij⟩ :=
    connected_exists_adj_crossing hgraph cut hnonempty hproper
  have hcapacity : (1 / 2 : ℝ) ≤ cutCapacity (halfGraphWeights graph) cut := by
    rw [cutCapacity]
    calc
      (1 / 2 : ℝ) = halfGraphWeights graph i j := by
        simp [halfGraphWeights, hij]
      _ ≤ ∑ k ∈ (Finset.univ.filter fun k => k ∉ cut),
          halfGraphWeights graph i k := by
        have hjmem : j ∈ Finset.univ.filter (fun k => k ∉ cut) := by simp [hj]
        exact Finset.single_le_sum
          (fun k _ => (halfGraphWeights graph).nonnegative i k) hjmem
      _ ≤ ∑ k ∈ cut, ∑ l ∈ (Finset.univ.filter fun l => l ∉ cut),
          halfGraphWeights graph k l := by
        apply Finset.single_le_sum (s := cut)
          (f := fun k => ∑ l ∈ (Finset.univ.filter fun l => l ∉ cut),
            halfGraphWeights graph k l)
        · intro k _
          exact Finset.sum_nonneg fun l _ => (halfGraphWeights graph).nonnegative k l
        · exact hi
  have hn : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hcard)
  have hdemand : cutDemand cut ≤ (1 / 2 : ℝ) := by
    rw [cutDemand]
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    nlinarith [sq_nonneg ((nodeCount Node : ℝ) - 2 * (cut.card : ℝ))]
  exact hdemand.trans hcapacity

/-- Half graph weights reproduce one half of ordinary graph TV. -/
lemma weightedTV_halfGraphWeights
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (prediction : Node → ℝ) :
    weightedTV (halfGraphWeights graph) prediction =
      (1 / 2 : ℝ) * graphTV graph prediction := by
  classical
  simp [weightedTV, graphTV, halfGraphWeights, Finset.mul_sum]

/-- The universal half-TV inequality `lem:universal-half-tv` in the paper.

For every nontrivial threshold set, connectedness supplies at least one
crossing edge, while normalized complete-graph demand is at most `1/2`.
Coarea then yields `D_N(x) ≤ (1/2) TV_graph(x)`.
-/
theorem universal_half_tv
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hgraph : graph.Connected)
    (prediction : Node → ℝ) :
    completeDisagreement prediction ≤
      (1 / 2 : ℝ) * graphTV graph prediction := by
  rw [← weightedTV_halfGraphWeights]
  exact (@cut_characterization Node inferInstance hgraph.nonempty
    (halfGraphWeights graph)).mp
    (halfGraphWeights_admissible graph hgraph (by
      have hpos := Fintype.card_pos_iff.mpr hgraph.nonempty
      simpa [nodeCount] using (show 1 ≤ Fintype.card Node by omega))) prediction

/-- A concrete nonconstant prediction witnessing equality on `Fin 2`. -/
def finTwoWitness : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else 1

/-- Every scalar profile on the single-edge graph `K₂` attains equality in
the half-TV inequality. -/
lemma twoNode_half_tv_equality (prediction : Fin 2 → ℝ) :
    completeDisagreement prediction =
      (1 / 2 : ℝ) * graphTV (⊤ : SimpleGraph (Fin 2)) prediction := by
  simp [completeDisagreement, graphTV, nodeCount]
  rw [abs_sub_comm (prediction 1)]
  ring

/-- Ordinary total variation on the single-edge graph is the endpoint
difference. -/
lemma graphTV_finTwo_top (prediction : Fin 2 → ℝ) :
    graphTV (⊤ : SimpleGraph (Fin 2)) prediction =
      |prediction 0 - prediction 1| := by
  simp [graphTV]
  rw [abs_sub_comm (prediction 1)]
  ring

/-- On the connected two-node complete graph the universal half-TV bound is
an equality.

This is the sharpness witness for the universal half-TV inequality
`lem:universal-half-tv`.
-/
lemma finTwo_half_tv_equality :
    completeDisagreement finTwoWitness =
      (1 / 2 : ℝ) * graphTV (⊤ : SimpleGraph (Fin 2)) finTwoWitness :=
  twoNode_half_tv_equality finTwoWitness

/-- The coefficient `1/2` is uniformly sharp over connected finite graphs.

Any coefficient that dominates complete disagreement by ordinary graph TV on
every connected finite graph must be at least `1/2`; the proof specializes to
the preceding `Fin 2` witness and notes that its graph TV is positive.
-/
private lemma completeDisagreement_ulift_finTwoWitness :
    completeDisagreement
      (fun i : ULift.{u} (Fin 2) => finTwoWitness i.down) = (1 / 2 : ℝ) := by
  rw [completeDisagreement]
  have houter :
      (∑ i : ULift.{u} (Fin 2), ∑ j : ULift.{u} (Fin 2),
        |finTwoWitness i.down - finTwoWitness j.down|) =
      ∑ i : Fin 2, ∑ j : ULift.{u} (Fin 2),
        |finTwoWitness i - finTwoWitness j.down| := by
    exact Equiv.sum_comp (Equiv.ulift.{u, 0})
      (fun i : Fin 2 => ∑ j : ULift.{u} (Fin 2),
        |finTwoWitness i - finTwoWitness j.down|)
  rw [houter]
  have hinner (i : Fin 2) :
      (∑ j : ULift.{u} (Fin 2), |finTwoWitness i - finTwoWitness j.down|) =
        ∑ j : Fin 2, |finTwoWitness i - finTwoWitness j| := by
    exact Equiv.sum_comp (Equiv.ulift.{u, 0})
      (fun j : Fin 2 => |finTwoWitness i - finTwoWitness j|)
  simp_rw [hinner]
  simp [nodeCount, finTwoWitness]
  norm_num

private lemma graphTV_ulift_finTwo_top :
    graphTV (⊤ : SimpleGraph (ULift.{u} (Fin 2)))
      (fun i => finTwoWitness i.down) = 1 := by
  let e : ULift.{u} (Fin 2) ≃ Fin 2 := Equiv.ulift
  have sum_ulift (f : ULift.{u} (Fin 2) → ℝ) :
      (∑ x, f x) = ∑ x : Fin 2, f (ULift.up x) := by
    apply Fintype.sum_equiv e f (fun x : Fin 2 => f (ULift.up x))
    intro x
    cases x
    rfl
  rw [graphTV, sum_ulift]
  simp_rw [sum_ulift]
  simp [finTwoWitness]
  norm_num

theorem universal_half_sharp
    (coefficient : ℝ)
    (hdomination :
      ∀ {Node : Type u} [Fintype Node] (graph : SimpleGraph Node),
        graph.Connected → ∀ prediction : Node → ℝ,
          completeDisagreement prediction ≤ coefficient * graphTV graph prediction) :
    (1 / 2 : ℝ) ≤ coefficient := by
  let prediction : ULift.{u} (Fin 2) → ℝ := fun i => finTwoWitness i.down
  have h := @hdomination (ULift.{u} (Fin 2)) inferInstance
    (⊤ : SimpleGraph (ULift.{u} (Fin 2))) SimpleGraph.connected_top prediction
  rw [completeDisagreement_ulift_finTwoWitness, graphTV_ulift_finTwo_top] at h
  norm_num at h ⊢
  linarith

/-- Admissibility forces the active weighted support to be connected.

Paper text after equation `eq:cut-domination`.  If the support were
disconnected, a nonempty proper connected component would have zero cut
capacity but strictly positive complete-graph demand.
-/
theorem admissible_support_connected
    {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (hcard : 1 ≤ nodeCount Node)
    (hβ : β.Admissible) :
    β.supportGraph.Connected := by
  classical
  have hcardpos : 0 < Fintype.card Node := by
    simpa [nodeCount] using (lt_of_lt_of_le Nat.zero_lt_one hcard)
  refine
    { preconnected := ?_
      nonempty := Fintype.card_pos_iff.mp hcardpos }
  intro u v
  by_contra huv
  let cut := Finset.univ.filter fun w => β.supportGraph.Reachable u w
  have hcut_nonempty : cut.Nonempty := ⟨u, by simp [cut]⟩
  have hv_not_mem : v ∉ cut := by
    simpa [cut] using huv
  have hcut_proper : cut ≠ Finset.univ := fun h => hv_not_mem (by simp [h])
  have hedge_zero : ∀ i ∈ cut, ∀ j ∉ cut, β i j = 0 := by
    intro i hi j hj
    apply le_antisymm
    · apply le_of_not_gt
      intro hpositive
      have hadj : β.supportGraph.Adj i j := by
        change i ≠ j ∧ (0 < β i j ∨ 0 < β j i)
        refine ⟨fun hij => ?_, Or.inl hpositive⟩
        subst j
        simp [β.diagonal] at hpositive
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hj (hi.trans hadj.reachable)
    · exact β.nonnegative i j
  have hcapacity : cutCapacity β cut = 0 := by
    rw [cutCapacity]
    exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hedge_zero i hi j (by simpa using hj)
  have hcut_card_pos : 0 < cut.card := Finset.card_pos.mpr hcut_nonempty
  have hcut_card_lt : cut.card < Fintype.card Node := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ cut, hcut_proper⟩)
  have hcut_card_posR : 0 < (cut.card : ℝ) := by exact_mod_cast hcut_card_pos
  have hcut_card_ltR : (cut.card : ℝ) < Fintype.card Node := by exact_mod_cast hcut_card_lt
  have hdemand_pos : 0 < cutDemand cut := by
    rw [cutDemand]
    have : 0 < (nodeCount Node : ℝ) - cut.card := by
      simpa [nodeCount] using sub_pos.mpr hcut_card_ltR
    positivity
  exact (not_lt_of_ge (by simpa [hcapacity] using hβ cut hcut_nonempty hcut_proper))
    hdemand_pos

end

end ComparatorAdaptiveNetworkRegret
