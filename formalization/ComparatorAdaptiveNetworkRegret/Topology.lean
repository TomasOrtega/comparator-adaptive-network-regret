import ComparatorAdaptiveNetworkRegret.Correction
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Asymptotics.Defs

open scoped BigOperators
open Filter

namespace ComparatorAdaptiveNetworkRegret

noncomputable section

/-!
# Topology-adapted certificates

This module states the topology-dependent constructions and finite graph
estimates from `sec:graph-factors` of `paper/main.tex`.  The graph API
uses symmetric matrix-valued `EdgeWeights`, while paths use Mathlib's
`SimpleGraph.Walk` and `Walk.IsPath`.  The final expansion section supplies
proofs for the comparison mentioned informally in the paper.
-/

/-- A symmetric choice of one simple route for every ordered vertex pair. -/
structure PathSystem {Node : Type*} (graph : SimpleGraph Node) where
  /-- The selected graph walk from `a` to `b`. -/
  route : ∀ a b : Node, graph.Walk a b
  /-- Selected routes have no repeated vertices. -/
  isPath : ∀ a b : Node, (route a b).IsPath
  /-- Reversing the ordered pair reverses the selected walk. -/
  reverse_route : ∀ a b : Node, route b a = (route a b).reverse

/-- The graph-constrained feasible set `C(G)`. -/
def EdgeWeights.FeasibleOn {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (graph : SimpleGraph Node) : Prop :=
  β.SupportedOn graph ∧ β.Admissible

namespace PathSystem

/-- Every connected simple graph admits a reversal-compatible simple path
system.

For each unordered pair, choose one simple walk in a fixed orientation and
use its reverse for the opposite orientation.  Mathlib's `Connected` already
contains the nonempty-vertex instance.  Finiteness is not needed for this
existence statement, though every later use in this project is finite.
-/
theorem nonempty_of_connected {Node : Type*} {graph : SimpleGraph Node}
    (hgraph : graph.Connected) :
    Nonempty (PathSystem graph) := by
  classical
  let p : ∀ a b : Node, graph.Walk a b := fun a b =>
    Classical.choose (hgraph.exists_isPath a b)
  have hp : ∀ a b : Node, (p a b).IsPath := fun a b =>
    Classical.choose_spec (hgraph.exists_isPath a b)
  let route : ∀ a b : Node, graph.Walk a b := fun a b =>
    if h : a = b then h ▸ (.nil : graph.Walk a a)
    else if WellOrderingRel a b then p a b else (p b a).reverse
  have route_of_lt {a b : Node} (hab : WellOrderingRel a b) :
      route a b = p a b := by
    simp only [route]
    split
    · rename_i h
      subst b
      exact (irrefl _ hab).elim
    · rfl
  have route_of_gt {a b : Node} (hba : WellOrderingRel b a) :
      route a b = (p b a).reverse := by
    simp only [route]
    split
    · rename_i h
      subst b
      exact (irrefl _ hba).elim
    · rw [ite_eq_right (asymm hba)]
  have route_self (a : Node) : route a a = (.nil : graph.Walk a a) := by
    simp [route]
  refine ⟨{ route := route, isPath := ?_, reverse_route := ?_ }⟩
  · intro a b
    rcases trichotomous_of WellOrderingRel a b with hab | rfl | hba
    · rw [route_of_lt hab]
      exact hp a b
    · rw [route_self]
      simp
    · rw [route_of_gt hba]
      exact (hp b a).reverse
  · intro a b
    rcases trichotomous_of WellOrderingRel a b with hab | rfl | hba
    · rw [route_of_lt hab, route_of_gt hab]
    · rw [route_self]
      simp
    · rw [route_of_gt hba, route_of_lt hba]
      simp

/-- Whether the route from `a` to `b` traverses the unordered edge `{i,j}`. -/
def UsesEdge {Node : Type*} {graph : SimpleGraph Node}
    (routes : PathSystem graph) (a b i j : Node) : Prop :=
  s(i, j) ∈ (routes.route a b).edges

/-- The normalized ordered-pair load on `{i,j}` induced by `routes`.

This is `b_e^R = N^-2 sum_ab 1{e in P_ab}` from `eq:edge-load`.
-/
noncomputable def pathLoad {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) (i j : Node) : ℝ := by
  classical
  exact (1 / ((nodeCount Node : ℝ) ^ 2)) *
    ∑ a, ∑ b, if routes.UsesEdge a b i j then (1 : ℝ) else 0

private lemma orderedPairCount_single_edge
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    (u v : Node) (huv : u ≠ v) :
    (∑ i, ∑ j, if s(i, j) = s(u, v) then (1 : ℝ) else 0) = 2 := by
  simp only [Sym2.eq_iff]
  have hor (i j : Node) :
      (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then (1 : ℝ) else 0) =
        (if i = u then if j = v then 1 else 0 else 0) +
          (if i = v then if j = u then 1 else 0 else 0) := by
    split_ifs <;> aesop
  simp_rw [hor, Finset.sum_add_distrib]
  simp
  norm_num

private lemma orderedPairCount_list
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    (edges : List (Sym2 Node)) (hnodup : edges.Nodup)
    (hnotDiag : ∀ edge ∈ edges, ¬ edge.IsDiag) :
    (∑ i, ∑ j, if s(i, j) ∈ edges then (1 : ℝ) else 0) =
      2 * edges.length := by
  induction edges with
  | nil => simp
  | cons edge edges ih =>
      rw [List.nodup_cons] at hnodup
      have htail : ∀ e ∈ edges, ¬ e.IsDiag := by
        intro e he
        exact hnotDiag e (List.mem_cons_of_mem edge he)
      have hhead :
          (∑ i, ∑ j, if s(i, j) = edge then (1 : ℝ) else 0) = 2 := by
        induction edge using Sym2.inductionOn with
        | _ u v =>
            apply orderedPairCount_single_edge u v
            simpa only [Sym2.mk_isDiag_iff] using hnotDiag s(u, v) (by simp)
      have hsplit (i j : Node) :
          (if s(i, j) ∈ edge :: edges then (1 : ℝ) else 0) =
            (if s(i, j) = edge then 1 else 0) +
              if s(i, j) ∈ edges then 1 else 0 := by
        by_cases heq : s(i, j) = edge
        · subst edge
          simp [hnodup.1]
        · by_cases hmem : s(i, j) ∈ edges <;> simp [heq, hmem]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hhead, ih hnodup.2 htail]
      simp
      ring

private lemma pathLoad_pos_iff_exists_usesEdge
    {Node : Type*} [Fintype Node] {graph : SimpleGraph Node}
    (routes : PathSystem graph) (i j : Node) :
    0 < routes.pathLoad i j ↔ ∃ a b, routes.UsesEdge a b i j := by
  classical
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : 0 < (1 / ((nodeCount Node : ℝ) ^ 2) : ℝ) := by positivity
  unfold pathLoad
  constructor
  · intro h
    have hs : 0 < ∑ a, ∑ b,
        if routes.UsesEdge a b i j then (1 : ℝ) else 0 :=
      pos_of_mul_pos_right h hc.le
    rw [Finset.sum_pos_iff_of_nonneg] at hs
    · obtain ⟨a, _, ha⟩ := hs
      rw [Finset.sum_pos_iff_of_nonneg] at ha
      · obtain ⟨b, _, hb⟩ := ha
        by_cases hab : routes.UsesEdge a b i j
        · exact ⟨a, b, hab⟩
        · simp [hab] at hb
      · intro b _
        split <;> positivity
    · intro a _
      apply Finset.sum_nonneg
      intro b _
      split <;> positivity
  · rintro ⟨a, b, hab⟩
    apply mul_pos hc
    rw [Finset.sum_pos_iff_of_nonneg]
    · refine ⟨a, Finset.mem_univ a, ?_⟩
      rw [Finset.sum_pos_iff_of_nonneg]
      · exact ⟨b, Finset.mem_univ b, by simp [hab]⟩
      · intro b' _
        split <;> positivity
    · intro a' _
      apply Finset.sum_nonneg
      intro b' _
      split <;> positivity

/-- Edge weights obtained by normalized all-pairs route counting. -/
noncomputable def pathWeights {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) : EdgeWeights Node := by
  classical
  exact
    { weight := routes.pathLoad
      symmetric := by
        intro i j
        unfold pathLoad
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : routes.UsesEdge a b i j
        · have h' : routes.UsesEdge a b j i := by
            simpa only [UsesEdge, Sym2.eq_swap] using h
          simp [h, h']
        · have h' : ¬ routes.UsesEdge a b j i := by
            simpa only [UsesEdge, Sym2.eq_swap] using h
          simp [h, h']
      nonnegative := by
        intro i j
        unfold pathLoad
        apply mul_nonneg
        · positivity
        · apply Finset.sum_nonneg
          intro a _
          apply Finset.sum_nonneg
          intro b _
          split <;> positivity
      diagonal := by
        intro i
        have hloop (a b : Node) : ¬ routes.UsesEdge a b i i := by
          intro h
          exact (routes.route a b).adj_of_mem_edges h |>.ne rfl
        simp [pathLoad, hloop] }

/-- Mean length of the ordered all-pairs routes. -/
noncomputable def averageRouteLength {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) : ℝ :=
  (1 / ((nodeCount Node : ℝ) ^ 2)) *
    ∑ a, ∑ b, ((routes.route a b).length : ℝ)

/-- Path-induced weights use only communication edges. -/
theorem pathWeights_supportedOn {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) :
    routes.pathWeights.SupportedOn graph := by
  intro i j hij
  change i ≠ j ∧
    (0 < routes.pathLoad i j ∨ 0 < routes.pathLoad j i) at hij
  rcases hij.2 with hpos | hpos
  · obtain ⟨a, b, hab⟩ :=
      (pathLoad_pos_iff_exists_usesEdge routes i j).mp hpos
    exact (routes.route a b).adj_of_mem_edges hab
  · obtain ⟨a, b, hab⟩ :=
      (pathLoad_pos_iff_exists_usesEdge routes j i).mp hpos
    exact ((routes.route a b).adj_of_mem_edges hab).symm

private lemma walk_exists_cut_crossing
    {Node : Type*} [DecidableEq Node] {graph : SimpleGraph Node}
    (cut : Finset Node) {a b : Node} (walk : graph.Walk a b)
    (ha : a ∈ cut) (hb : b ∉ cut) :
    ∃ i ∈ cut, ∃ j ∉ cut, s(i, j) ∈ walk.edges := by
  induction walk with
  | nil => exact (hb ha).elim
  | @cons u v w huv walk ih =>
      by_cases hv : v ∈ cut
      · obtain ⟨i, hi, j, hj, hedge⟩ := ih hv hb
        exact ⟨i, hi, j, hj, by simp [hedge]⟩
      · exact ⟨u, ha, v, hv, by simp⟩

/-- Normalized path loads satisfy every cut constraint. -/
theorem pathWeights_admissible {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) :
    routes.pathWeights.Admissible := by
  classical
  intro cut hcutNonempty hcutProper
  let complement : Finset Node := cutᶜ
  let separated : Node → Node → Prop := fun a b ↦
    (a ∈ cut ∧ b ∈ complement) ∨ (a ∈ complement ∧ b ∈ cut)
  let crossingCount : Node → Node → ℝ := fun a b ↦
    ∑ i ∈ cut, ∑ j ∈ complement,
      if routes.UsesEdge a b i j then 1 else 0
  have hcross (a b : Node) (hsep : separated a b) :
      (1 : ℝ) ≤ crossingCount a b := by
    have produceCrossing
        (x y : Node)
        (hedge : ∃ i ∈ cut, ∃ j ∈ complement,
          routes.UsesEdge x y i j) :
        (1 : ℝ) ≤ crossingCount x y := by
      obtain ⟨i, hi, j, hj, hij⟩ := hedge
      unfold crossingCount
      calc
        (1 : ℝ) = if routes.UsesEdge x y i j then 1 else 0 := by
          simp [hij]
        _ ≤ ∑ j ∈ complement,
            if routes.UsesEdge x y i j then 1 else 0 := by
          apply Finset.single_le_sum
            (f := fun j' ↦ if routes.UsesEdge x y i j' then (1 : ℝ) else 0)
            (s := complement) (a := j)
          · intro j' _
            split <;> positivity
          · exact hj
        _ ≤ ∑ i ∈ cut, ∑ j ∈ complement,
            if routes.UsesEdge x y i j then 1 else 0 := by
          apply Finset.single_le_sum
            (f := fun i' ↦ ∑ j ∈ complement,
              if routes.UsesEdge x y i' j then (1 : ℝ) else 0)
            (s := cut) (a := i)
          · intro i' _
            apply Finset.sum_nonneg
            intro j' _
            split <;> positivity
          · exact hi
    rcases hsep with hforward | hbackward
    · have hb : b ∉ cut := by simpa [complement] using hforward.2
      obtain ⟨i, hi, j, hj, hedge⟩ :=
        walk_exists_cut_crossing cut (routes.route a b) hforward.1 hb
      apply produceCrossing a b
      exact ⟨i, hi, j, by simpa [complement] using hj, hedge⟩
    · have ha : a ∉ cut := by simpa [complement] using hbackward.1
      obtain ⟨i, hi, j, hj, hedge⟩ :=
        walk_exists_cut_crossing cut (routes.route b a) hbackward.2 ha
      have hedge' : routes.UsesEdge a b i j := by
        have hedgeBA : routes.UsesEdge b a i j := hedge
        unfold UsesEdge at hedgeBA ⊢
        rw [routes.reverse_route a b] at hedgeBA
        simpa using hedgeBA
      apply produceCrossing a b
      exact ⟨i, hi, j, by simpa [complement] using hj, hedge'⟩
  have hseparatedCount :
      (∑ a, ∑ b, if separated a b then (1 : ℝ) else 0) =
        2 * (cut.card : ℝ) * (complement.card : ℝ) := by
    have hterm (a b : Node) :
        (if separated a b then (1 : ℝ) else 0) =
          (if a ∈ cut then if b ∈ complement then 1 else 0 else 0) +
            (if a ∈ complement then if b ∈ cut then 1 else 0 else 0) := by
      unfold separated
      split_ifs <;> aesop
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
    ring
  have hcount :
      2 * (cut.card : ℝ) * (complement.card : ℝ) ≤
        ∑ a, ∑ b, crossingCount a b := by
    rw [← hseparatedCount]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    by_cases hsep : separated a b
    · simpa [hsep] using hcross a b hsep
    · simp only [ite_eq_right hsep]
      unfold crossingCount
      positivity
  have hexchange :
      (∑ i ∈ cut, ∑ j ∈ complement, ∑ a, ∑ b,
          if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
        ∑ a, ∑ b, crossingCount a b := by
    unfold crossingCount
    calc
      (∑ i ∈ cut, ∑ j ∈ complement, ∑ a, ∑ b,
          if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
          ∑ i ∈ cut, ∑ a, ∑ j ∈ complement, ∑ b,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ i ∈ cut, ∑ j ∈ complement, ∑ b,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = ∑ a, ∑ i ∈ cut, ∑ b, ∑ j ∈ complement,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i ∈ cut, ∑ j ∈ complement,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
  have hfilter :
      (Finset.univ.filter fun j ↦ j ∉ cut) = complement := by
    ext j
    simp [complement]
  have hcapacity :
      cutCapacity routes.pathWeights cut =
        (1 / ((nodeCount Node : ℝ) ^ 2)) *
          ∑ a, ∑ b, crossingCount a b := by
    unfold cutCapacity
    simp only [pathWeights, pathLoad]
    rw [hfilter]
    simp_rw [← Finset.mul_sum]
    rw [hexchange]
  rw [hcapacity]
  have hnNat : 0 < nodeCount Node := by
    simpa [nodeCount] using hcutNonempty.card_pos.trans_le
      (Finset.card_le_univ cut)
  have hn : (0 : ℝ) < nodeCount Node := by exact_mod_cast hnNat
  have hcomplementCard :
      (complement.card : ℝ) =
        (nodeCount Node : ℝ) - (cut.card : ℝ) := by
    unfold complement
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ cut)]
    rfl
  calc
    cutDemand cut =
        (1 / ((nodeCount Node : ℝ) ^ 2)) *
          (2 * (cut.card : ℝ) * (complement.card : ℝ)) := by
      unfold cutDemand
      rw [hcomplementCard]
      ring
    _ ≤ (1 / ((nodeCount Node : ℝ) ^ 2)) *
          ∑ a, ∑ b, crossingCount a b :=
      mul_le_mul_of_nonneg_left hcount (by positivity)

/-- Path-induced weights belong to the graph-constrained feasible set. -/
theorem pathWeights_feasibleOn {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) :
    routes.pathWeights.FeasibleOn graph := by
  exact ⟨routes.pathWeights_supportedOn, routes.pathWeights_admissible⟩

/-- Total undirected load equals the average ordered route length. -/
theorem totalEdgeMass_pathWeights {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) :
    totalEdgeMass routes.pathWeights = routes.averageRouteLength := by
  classical
  have hroute (a b : Node) :
      (∑ i, ∑ j, if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
        2 * (routes.route a b).length := by
    calc
      (∑ i, ∑ j, if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
          ∑ i, ∑ j,
            if s(i, j) ∈ (routes.route a b).edges then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : routes.UsesEdge a b i j
        · have hm : s(i, j) ∈ (routes.route a b).edges := h
          simp only [ite_eq_left h, ite_eq_left hm]
        · have hm : s(i, j) ∉ (routes.route a b).edges := h
          simp only [ite_eq_right h, ite_eq_right hm]
      _ = 2 * (routes.route a b).length := by
        simpa only [SimpleGraph.Walk.length_edges] using
          orderedPairCount_list (routes.route a b).edges
            (routes.isPath a b).isTrail.edges_nodup
            (fun edge hedge ↦
              graph.not_isDiag_of_mem_edgeSet
                ((routes.route a b).edges_subset_edgeSet hedge))
  have hexchange :
      (∑ i, ∑ j, ∑ a, ∑ b,
          if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
        ∑ a, ∑ b, ∑ i, ∑ j,
          if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
    calc
      (∑ i, ∑ j, ∑ a, ∑ b,
          if routes.UsesEdge a b i j then (1 : ℝ) else 0) =
          ∑ i, ∑ a, ∑ j, ∑ b,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j,
            if routes.UsesEdge a b i j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
  unfold totalEdgeMass averageRouteLength
  simp only [pathWeights, pathLoad]
  simp_rw [← Finset.mul_sum]
  rw [hexchange]
  simp_rw [hroute]
  simp_rw [← Finset.mul_sum]
  ring

/-- The mass-program objective of path weights is twice the normalized total
route length. -/
theorem twice_totalEdgeMass_pathWeights {Node : Type*} [Fintype Node]
    {graph : SimpleGraph Node} (routes : PathSystem graph) :
    2 * totalEdgeMass routes.pathWeights =
      (2 / ((nodeCount Node : ℝ) ^ 2)) *
        ∑ a, ∑ b, ((routes.route a b).length : ℝ) := by
  rw [totalEdgeMass_pathWeights]
  unfold averageRouteLength
  ring

end PathSystem

/-- Mean ordered-pair graph distance, with the same normalization as route
mass. -/
noncomputable def averageGraphDistance {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) : ℝ :=
  (1 / ((nodeCount Node : ℝ) ^ 2)) *
    ∑ a, ∑ b, (graph.dist a b : ℝ)

/-- Every path system has at least the average graph distance in total mass. -/
theorem averageGraphDistance_le_pathMass
    {Node : Type*} [Fintype Node] {graph : SimpleGraph Node}
    (routes : PathSystem graph) :
    averageGraphDistance graph ≤ totalEdgeMass routes.pathWeights := by
  rw [routes.totalEdgeMass_pathWeights]
  unfold averageGraphDistance PathSystem.averageRouteLength
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact_mod_cast graph.dist_le (routes.route a b)

/-- Maximum normalized incident load `max_i kappa_i`. -/
noncomputable def maxLoadObjective {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) : ℝ :=
  sSup (Set.range fun i => incidentLoad β i)

/-- Twice the total undirected mass `2 ||beta||_1`. -/
def massObjective {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) : ℝ :=
  2 * totalEdgeMass β

/-- Largest nodewise scale used by a common-maximum normalization. -/
noncomputable def maximumLocalScale {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) : ℝ :=
  sSup (Set.range fun i => localScale gradientBound β i)

/-- The mass objective is the average normalized incident load. -/
theorem massObjective_eq_average_incidentLoad
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (β : EdgeWeights Node) :
    massObjective β = average (incidentLoad β) := by
  unfold massObjective totalEdgeMass average incidentLoad
  rw [← Finset.mul_sum]
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Average incident load never exceeds maximum incident load. -/
theorem massObjective_le_maxLoadObjective
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (β : EdgeWeights Node) :
    massObjective β ≤ maxLoadObjective β := by
  rw [massObjective_eq_average_incidentLoad]
  have hbdd : BddAbove (Set.range fun i ↦ incidentLoad β i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hle (i : Node) : incidentLoad β i ≤ maxLoadObjective β := by
    exact le_csSup hbdd (Set.mem_range_self i)
  unfold average
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).2
  calc
    ∑ i, incidentLoad β i ≤ ∑ _i : Node, maxLoadObjective β :=
      Finset.sum_le_sum fun i _ ↦ hle i
    _ = maxLoadObjective β * nodeCount Node := by
      simp [nodeCount, mul_comm]

/-- The average-to-maximum improvement is strict for nonconstant loads. -/
theorem massObjective_lt_maxLoadObjective_of_nonconstant
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (β : EdgeWeights Node)
    (hnonconstant : ∃ i j, incidentLoad β i ≠ incidentLoad β j) :
    massObjective β < maxLoadObjective β := by
  rw [massObjective_eq_average_incidentLoad]
  have hbdd : BddAbove (Set.range fun i ↦ incidentLoad β i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hle (i : Node) : incidentLoad β i ≤ maxLoadObjective β := by
    exact le_csSup hbdd (Set.mem_range_self i)
  obtain ⟨i, j, hij⟩ := hnonconstant
  have hstrict : ∃ k, incidentLoad β k < maxLoadObjective β := by
    by_cases hi : incidentLoad β i = maxLoadObjective β
    · refine ⟨j, lt_of_le_of_ne (hle j) ?_⟩
      intro hj
      exact hij (hi.trans hj.symm)
    · exact ⟨i, lt_of_le_of_ne (hle i) hi⟩
  unfold average
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast Fintype.card_pos
  apply (div_lt_iff₀ hn).2
  calc
    ∑ i, incidentLoad β i < ∑ _i : Node, maxLoadObjective β := by
      apply Finset.sum_lt_sum
      · intro k _
        exact hle k
      · obtain ⟨k, hk⟩ := hstrict
        exact ⟨k, Finset.mem_univ k, hk⟩
    _ = maxLoadObjective β * nodeCount Node := by
      simp [nodeCount, mul_comm]

/-- The average local scale is no larger than the largest local scale. -/
theorem averageLocalScale_le_maximumLocalScale
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (β : EdgeWeights Node) :
    averageLocalScale gradientBound β ≤
      maximumLocalScale gradientBound β := by
  have hbdd : BddAbove
      (Set.range fun i ↦ localScale gradientBound β i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hle (i : Node) :
      localScale gradientBound β i ≤ maximumLocalScale gradientBound β := by
    exact le_csSup hbdd (Set.mem_range_self i)
  unfold averageLocalScale average
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).2
  calc
    ∑ i, localScale gradientBound β i ≤
        ∑ _i : Node, maximumLocalScale gradientBound β :=
      Finset.sum_le_sum fun i _ ↦ hle i
    _ = maximumLocalScale gradientBound β * nodeCount Node := by
      simp [nodeCount, mul_comm]

/-- Positive scaling makes the average-scale improvement strict when the
incident loads are nonconstant. -/
theorem averageLocalScale_lt_maximumLocalScale_of_nonconstant
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (hgradientBound : 0 < gradientBound)
    (β : EdgeWeights Node)
    (hnonconstant : ∃ i j, incidentLoad β i ≠ incidentLoad β j) :
    averageLocalScale gradientBound β <
      maximumLocalScale gradientBound β := by
  have hbdd : BddAbove
      (Set.range fun i ↦ localScale gradientBound β i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hle (i : Node) :
      localScale gradientBound β i ≤ maximumLocalScale gradientBound β := by
    exact le_csSup hbdd (Set.mem_range_self i)
  obtain ⟨i, j, hij⟩ := hnonconstant
  have hlocal : localScale gradientBound β i ≠
      localScale gradientBound β j := by
    intro h
    apply hij
    unfold localScale at h
    have := (mul_left_cancel₀ hgradientBound.ne' h)
    linarith
  have hstrict : ∃ k,
      localScale gradientBound β k < maximumLocalScale gradientBound β := by
    by_cases hi : localScale gradientBound β i =
        maximumLocalScale gradientBound β
    · refine ⟨j, lt_of_le_of_ne (hle j) ?_⟩
      intro hj
      exact hlocal (hi.trans hj.symm)
    · exact ⟨i, lt_of_le_of_ne (hle i) hi⟩
  unfold averageLocalScale average
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast Fintype.card_pos
  apply (div_lt_iff₀ hn).2
  calc
    ∑ i, localScale gradientBound β i <
        ∑ _i : Node, maximumLocalScale gradientBound β := by
      apply Finset.sum_lt_sum
      · intro k _
        exact hle k
      · obtain ⟨k, hk⟩ := hstrict
        exact ⟨k, Finset.mem_univ k, hk⟩
    _ = maximumLocalScale gradientBound β * nodeCount Node := by
      simp [nodeCount, mul_comm]

/-- The mass-program objective of path weights is twice the normalized total
route length. -/
theorem PathSystem.massObjective_pathWeights
    {Node : Type*} [Fintype Node] {graph : SimpleGraph Node}
    (routes : PathSystem graph) :
    massObjective routes.pathWeights =
      (2 / ((nodeCount Node : ℝ) ^ 2)) *
        ∑ a, ∑ b, ((routes.route a b).length : ℝ) := by
  exact routes.twice_totalEdgeMass_pathWeights

/-- A feasible certificate solving the maximum-load linear program. -/
def EdgeWeights.MinimizesMaxLoadOn {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (graph : SimpleGraph Node) : Prop :=
  β.FeasibleOn graph ∧
    ∀ γ : EdgeWeights Node, γ.FeasibleOn graph →
      maxLoadObjective β ≤ maxLoadObjective γ

/-- A feasible certificate solving the total-mass linear program. -/
def EdgeWeights.MinimizesMassOn {Node : Type*} [Fintype Node]
    (β : EdgeWeights Node) (graph : SimpleGraph Node) : Prop :=
  β.FeasibleOn graph ∧
    ∀ γ : EdgeWeights Node, γ.FeasibleOn graph →
      massObjective β ≤ massObjective γ

/-- Vertices on the `i` side after deleting the edge `{i,j}`. -/
noncomputable def treeEdgeComponent {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (i j : Node) : Finset Node := by
  classical
  exact Finset.univ.filter fun v =>
    (graph.deleteEdges {s(i, j)}).Reachable i v

private lemma mem_treeEdgeComponent_left
    {Node : Type*} [Fintype Node] (graph : SimpleGraph Node) (i j : Node) :
    i ∈ treeEdgeComponent graph i j := by
  simp [treeEdgeComponent]

private lemma not_mem_treeEdgeComponent_right
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    {i j : Node} (hij : graph.Adj i j) :
    j ∉ treeEdgeComponent graph i j := by
  have hbridge : graph.IsBridge s(i, j) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic) hij
  simpa [treeEdgeComponent, SimpleGraph.isBridge_iff] using hbridge

private lemma crossing_treeEdgeComponent_eq_edge
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) {i j a b : Node}
    (ha : a ∈ treeEdgeComponent graph i j)
    (hb : b ∉ treeEdgeComponent graph i j) (hab : graph.Adj a b) :
    s(a, b) = s(i, j) := by
  have hra : (graph.deleteEdges {s(i, j)}).Reachable i a := by
    simpa [treeEdgeComponent] using ha
  by_contra hedge
  have hab' : (graph.deleteEdges {s(i, j)}).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hab, by simpa using hedge⟩
  have hrb := hra.trans hab'.reachable
  exact hb (by simpa [treeEdgeComponent] using hrb)

private lemma cutCapacity_treeEdgeComponent_eq
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    (β : EdgeWeights Node) (hsupport : β.SupportedOn graph)
    {i j : Node} (hij : graph.Adj i j) :
    cutCapacity β (treeEdgeComponent graph i j) = β i j := by
  classical
  let cut := treeEdgeComponent graph i j
  have hi : i ∈ cut := mem_treeEdgeComponent_left graph i j
  have hj : j ∉ cut := not_mem_treeEdgeComponent_right graph htree hij
  have hzero {a b : Node} (ha : a ∈ cut) (hb : b ∉ cut)
      (hpair : ¬(a = i ∧ b = j)) : β a b = 0 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hpos
      have habSupport : β.supportGraph.Adj a b := by
        change a ≠ b ∧ (0 < β a b ∨ 0 < β b a)
        refine ⟨?_, Or.inl hpos⟩
        intro hab
        subst b
        rw [β.diagonal] at hpos
        linarith
      have habGraph := hsupport habSupport
      have hedge := crossing_treeEdgeComponent_eq_edge graph ha hb habGraph
      simp only [Sym2.eq_iff] at hedge
      rcases hedge with h | h
      · exact hpair h
      · exact hj (h.1 ▸ ha)
    · exact β.nonnegative a b
  rw [cutCapacity]
  calc
    (∑ a ∈ cut, ∑ b ∈ (Finset.univ.filter fun b => b ∉ cut), β a b) =
        ∑ b ∈ (Finset.univ.filter fun b => b ∉ cut), β i b := by
      apply Finset.sum_eq_single i
      · intro a ha hne
        apply Finset.sum_eq_zero
        intro b hbmem
        have hb : b ∉ cut := by simpa using hbmem
        exact hzero ha hb (fun h => hne h.1)
      · exact fun hnot => (hnot hi).elim
    _ = β i j := by
      apply Finset.sum_eq_single j
      · intro b hbmem hne
        have hb : b ∉ cut := by simpa using hbmem
        exact hzero hi hb (fun h => hne h.2)
      · intro hnot
        exact (hnot (by simp [hj])).elim

/-- A tree edge alone must carry the complete demand of its deletion cut. -/
theorem tree_edge_weight_lower_bound
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    (β : EdgeWeights Node) (hβ : β.FeasibleOn graph)
    {i j : Node} (hij : graph.Adj i j) :
    (2 * ((treeEdgeComponent graph i j).card : ℝ) *
        ((nodeCount Node : ℝ) - ((treeEdgeComponent graph i j).card : ℝ))) /
        ((nodeCount Node : ℝ) ^ 2) ≤ β i j := by
  have hcut_nonempty : (treeEdgeComponent graph i j).Nonempty :=
    ⟨i, mem_treeEdgeComponent_left graph i j⟩
  have hcut_proper : treeEdgeComponent graph i j ≠ Finset.univ := by
    intro h
    have : j ∈ treeEdgeComponent graph i j := by rw [h]; simp
    exact not_mem_treeEdgeComponent_right graph htree hij this
  have hbound := hβ.2 (treeEdgeComponent graph i j) hcut_nonempty hcut_proper
  rw [cutCapacity_treeEdgeComponent_eq graph htree β hβ.1 hij] at hbound
  exact hbound

/-- The symmetric unique-path system of a tree. -/
noncomputable def treePathSystem {Node : Type*} {graph : SimpleGraph Node}
    (htree : graph.IsTree) : PathSystem graph := by
  classical
  exact
    { route := fun a b => Classical.choose (htree.existsUnique_path a b)
      isPath := by
        intro a b
        exact Classical.choose_spec (htree.existsUnique_path a b) |>.1
      reverse_route := by
        intro a b
        apply (htree.existsUnique_path b a).unique
        · exact Classical.choose_spec (htree.existsUnique_path b a) |>.1
        · exact (Classical.choose_spec (htree.existsUnique_path a b) |>.1).reverse }

private lemma tree_deleteEdge_reachable_from_endpoint
    {Node : Type*} (graph : SimpleGraph Node) (htree : graph.IsTree)
    {i j : Node} (hij : graph.Adj i j) (x : Node) :
    (graph.deleteEdges {s(i, j)}).Reachable i x ∨
      (graph.deleteEdges {s(i, j)}).Reachable j x := by
  classical
  let deleted := graph.deleteEdges {s(i, j)}
  let side : Node → Prop := fun v =>
    deleted.Reachable i v ∨ deleted.Reachable j v
  have step {u v : Node} (hu : side u) (huv : graph.Adj u v) : side v := by
    by_cases he : s(u, v) = s(i, j)
    · simp only [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have huv' : deleted.Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv, by simpa using he⟩
      rcases hu with hu | hu
      · exact Or.inl (hu.trans huv'.reachable)
      · exact Or.inr (hu.trans huv'.reachable)
  have walk_side {u v : Node} (p : graph.Walk u v) : side u → side v := by
    induction p with
    | nil => exact id
    | cons huv p ih => exact fun hu => ih (step hu huv)
  obtain ⟨p⟩ := htree.connected i x
  exact walk_side p (Or.inl .rfl)

private lemma tree_not_reachable_deleteEdge_iff_opposite
    {Node : Type*} (graph : SimpleGraph Node) (htree : graph.IsTree)
    {a b i j : Node} (hij : graph.Adj i j) :
    ¬(graph.deleteEdges {s(i, j)}).Reachable a b ↔
      (((graph.deleteEdges {s(i, j)}).Reachable i a ∧
          ¬(graph.deleteEdges {s(i, j)}).Reachable i b) ∨
        (¬(graph.deleteEdges {s(i, j)}).Reachable i a ∧
          (graph.deleteEdges {s(i, j)}).Reachable i b)) := by
  let deleted := graph.deleteEdges {s(i, j)}
  have hbridge : ¬deleted.Reachable i j :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hij)
  constructor
  · intro hab
    rcases tree_deleteEdge_reachable_from_endpoint graph htree hij a with hai | haj
    · rcases tree_deleteEdge_reachable_from_endpoint graph htree hij b with hbi | hbj
      · exact (hab (hai.symm.trans hbi)).elim
      · refine Or.inl ⟨hai, ?_⟩
        intro hbi
        exact hbridge (hbi.trans hbj.symm)
    · rcases tree_deleteEdge_reachable_from_endpoint graph htree hij b with hbi | hbj
      · refine Or.inr ⟨?_, hbi⟩
        intro hai
        exact hbridge (hai.trans haj.symm)
      · exact (hab (haj.symm.trans hbj)).elim
  · rintro (⟨hai, hbi⟩ | ⟨hai, hbi⟩) hab
    · exact hbi (hai.trans hab)
    · exact hai (hbi.trans hab.symm)

private lemma treePathSystem_usesEdge_iff_not_reachable
    {Node : Type*} (graph : SimpleGraph Node) (htree : graph.IsTree)
    {a b i j : Node} :
    (treePathSystem htree).UsesEdge a b i j ↔
      ¬(graph.deleteEdges {s(i, j)}).Reachable a b := by
  classical
  constructor
  · intro hedge hab
    obtain ⟨p, hp⟩ :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp hab
    have hroute : (treePathSystem htree).route a b = p.toPath := by
      apply (htree.existsUnique_path a b).unique
      · exact (treePathSystem htree).isPath a b
      · exact p.toPath.property
    unfold PathSystem.UsesEdge at hedge
    rw [hroute] at hedge
    exact hp (p.edges_toPath_subset_edges hedge)
  · intro hab
    exact ((treePathSystem htree).route a b).mem_edges_of_not_reachable_deleteEdges hab

/-- A unique tree path uses an edge exactly when its endpoints lie on
opposite sides of the component cut created by deleting that edge. -/
theorem treePathSystem_usesEdge_iff_opposite_components
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    {a b i j : Node} (hij : graph.Adj i j) :
    (treePathSystem htree).UsesEdge a b i j ↔
      ((a ∈ treeEdgeComponent graph i j ∧
          b ∉ treeEdgeComponent graph i j) ∨
        (a ∉ treeEdgeComponent graph i j ∧
          b ∈ treeEdgeComponent graph i j)) := by
  rw [treePathSystem_usesEdge_iff_not_reachable graph htree,
    tree_not_reachable_deleteEdge_iff_opposite graph htree hij]
  simp only [treeEdgeComponent, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A tree edge's unique-path load is exactly the demand of its deletion
cut. -/
theorem treePathSystem_pathLoad_eq_cutDemand
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    {i j : Node} (hij : graph.Adj i j) :
    (treePathSystem htree).pathLoad i j =
      cutDemand (treeEdgeComponent graph i j) := by
  classical
  rw [← completeDisagreement_cutIndicator (treeEdgeComponent graph i j)]
  have hsum :
      (∑ a, ∑ b,
          if (treePathSystem htree).UsesEdge a b i j then (1 : ℝ) else 0) =
        ∑ a, ∑ b,
          |cutIndicator (treeEdgeComponent graph i j) a -
            cutIndicator (treeEdgeComponent graph i j) b| := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [treePathSystem_usesEdge_iff_opposite_components graph htree hij]
    by_cases ha : a ∈ treeEdgeComponent graph i j <;>
      by_cases hb : b ∈ treeEdgeComponent graph i j <;>
        simp [cutIndicator, ha, hb]
  unfold PathSystem.pathLoad completeDisagreement
  rw [hsum]
  ring

/-- Unique-path tree weights are componentwise no larger than any feasible
tree certificate. -/
theorem tree_pathWeights_componentwise_minimal
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    (β : EdgeWeights Node) (hβ : β.FeasibleOn graph) (i j : Node) :
    (treePathSystem htree).pathWeights i j ≤ β i j := by
  by_cases hij : graph.Adj i j
  · change (treePathSystem htree).pathLoad i j ≤ β i j
    rw [treePathSystem_pathLoad_eq_cutDemand graph htree hij]
    simpa [cutDemand] using tree_edge_weight_lower_bound graph htree β hβ hij
  · have hnpos : ¬0 < (treePathSystem htree).pathWeights i j := by
      intro hpos
      have hne : i ≠ j := by
        intro h
        subst j
        rw [(treePathSystem htree).pathWeights.diagonal] at hpos
        linarith
      have hsupp : (treePathSystem htree).pathWeights.supportGraph.Adj i j :=
        ⟨hne, Or.inl hpos⟩
      exact hij (PathSystem.pathWeights_supportedOn (treePathSystem htree) hsupp)
    exact (le_of_not_gt hnpos).trans (β.nonnegative i j)

/-- Every tree edge has positive unique-path load, so the active support is
the whole tree. -/
theorem tree_pathWeights_supportGraph
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree) :
    (treePathSystem htree).pathWeights.supportGraph = graph := by
  classical
  apply le_antisymm
  · exact PathSystem.pathWeights_supportedOn (treePathSystem htree)
  · intro i j hij
    change i ≠ j ∧
      (0 < (treePathSystem htree).pathLoad i j ∨
        0 < (treePathSystem htree).pathLoad j i)
    refine ⟨hij.ne, Or.inl ?_⟩
    apply (PathSystem.pathLoad_pos_iff_exists_usesEdge (treePathSystem htree) i j).mpr
    refine ⟨i, j, ?_⟩
    unfold PathSystem.UsesEdge
    have hroute : (treePathSystem htree).route i j = hij.toWalk := by
      apply (htree.existsUnique_path i j).unique
      · exact (treePathSystem htree).isPath i j
      · exact hij.isPath_toWalk
    rw [hroute]
    simp

/-- Unique-path tree weights minimize the maximum-load objective. -/
theorem tree_pathWeights_minimize_maxLoad
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree) :
    ((treePathSystem htree).pathWeights).MinimizesMaxLoadOn graph := by
  obtain ⟨root⟩ := htree.connected.nonempty
  constructor
  · exact PathSystem.pathWeights_feasibleOn (treePathSystem htree)
  · intro β hβ
    unfold maxLoadObjective
    apply csSup_le ⟨_, Set.mem_range_self root⟩
    rintro _ ⟨i, rfl⟩
    have hincident :
        incidentLoad (treePathSystem htree).pathWeights i ≤ incidentLoad β i := by
      unfold incidentLoad
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact tree_pathWeights_componentwise_minimal graph htree β hβ i j
    exact hincident.trans
      (le_csSup (Set.Finite.bddAbove (Set.finite_range _))
        (Set.mem_range_self i))

/-- Unique-path tree weights minimize the total-mass objective. -/
theorem tree_pathWeights_minimize_mass
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree) :
    ((treePathSystem htree).pathWeights).MinimizesMassOn graph := by
  constructor
  · exact PathSystem.pathWeights_feasibleOn (treePathSystem htree)
  · intro β hβ
    unfold massObjective totalEdgeMass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact tree_pathWeights_componentwise_minimal graph htree β hβ i j

/-- The branch through `neighbor` after deleting all edges incident to
`root`. -/
noncomputable def treeBranchVertices {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (root neighbor : Node) : Finset Node := by
  classical
  exact Finset.univ.filter fun v =>
    (graph.deleteIncidenceSet root).Reachable neighbor v

private lemma tree_exists_branch_neighbor
    {Node : Type*} (graph : SimpleGraph Node) (htree : graph.IsTree)
    (root : Node) {v : Node} (hv : v ≠ root) :
    ∃ neighbor, graph.Adj root neighbor ∧
      (graph.deleteIncidenceSet root).Reachable neighbor v := by
  classical
  let deleted := graph.deleteIncidenceSet root
  let covered : Node → Prop := fun x =>
    x = root ∨ ∃ neighbor, graph.Adj root neighbor ∧
      deleted.Reachable neighbor x ∧ x ≠ root
  have step {u w : Node} (hu : covered u) (huw : graph.Adj u w) : covered w := by
    rcases hu with hu | ⟨neighbor, hneighbor, hreach, hu⟩
    · subst u
      by_cases hw : w = root
      · exact Or.inl hw
      · exact Or.inr ⟨w, huw, .rfl, hw⟩
    · by_cases hw : w = root
      · exact Or.inl hw
      · have huw' : deleted.Adj u w := by
          rw [SimpleGraph.deleteIncidenceSet_adj]
          exact ⟨huw, hu, hw⟩
        exact Or.inr ⟨neighbor, hneighbor, hreach.trans huw'.reachable, hw⟩
  have walk_covered {u w : Node} (p : graph.Walk u w) : covered u → covered w := by
    induction p with
    | nil => exact id
    | cons huw p ih => exact fun hu => ih (step hu huw)
  obtain ⟨p⟩ := htree.connected root v
  rcases walk_covered p (Or.inl rfl) with h | ⟨neighbor, hn, hreach, _⟩
  · exact (hv h).elim
  · exact ⟨neighbor, hn, hreach⟩

private lemma tree_branch_neighbor_unique
    {Node : Type*} (graph : SimpleGraph Node) (htree : graph.IsTree)
    {root neighbor₁ neighbor₂ v : Node}
    (hneighbor₁ : graph.Adj root neighbor₁)
    (hneighbor₂ : graph.Adj root neighbor₂)
    (h₁ : (graph.deleteIncidenceSet root).Reachable neighbor₁ v)
    (h₂ : (graph.deleteIncidenceSet root).Reachable neighbor₂ v) :
    neighbor₁ = neighbor₂ := by
  classical
  by_contra hne
  let deletedEdge := graph.deleteEdges {s(root, neighbor₁)}
  have hmono : graph.deleteIncidenceSet root ≤ deletedEdge := by
    intro x y hxy
    rw [SimpleGraph.deleteIncidenceSet_adj] at hxy
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy.1, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hedge
    simp only [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hxr, hyn⟩ | ⟨hxn, hyr⟩
    · exact hxy.2.1 hxr
    · exact hxy.2.2 hyr
  have hreach : deletedEdge.Reachable neighbor₁ neighbor₂ :=
    (h₁.trans h₂.symm).mono hmono
  have hspoke : deletedEdge.Adj neighbor₂ root := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hneighbor₂.symm, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h₂r, _⟩ | ⟨h₂n, _⟩)
    · exact hneighbor₂.ne h₂r.symm
    · exact hne h₂n.symm
  have hbridge : ¬deletedEdge.Reachable root neighbor₁ :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic)
      hneighbor₁
  exact hbridge (hreach.trans hspoke.reachable).symm

private lemma not_treeBranch_reachable_root
    {Node : Type*} (graph : SimpleGraph Node) (root neighbor : Node)
    (hneighbor : graph.Adj root neighbor) :
    ¬(graph.deleteIncidenceSet root).Reachable neighbor root := by
  intro hreach
  obtain ⟨p⟩ := hreach.symm
  cases p with
  | nil => exact hneighbor.ne rfl
  | cons hadj _ =>
      exact (SimpleGraph.deleteIncidenceSet_adj.mp hadj).2.1 rfl

private lemma treeBranchVertices_eq_treeEdgeComponent
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree)
    {root neighbor : Node} (hneighbor : graph.Adj root neighbor) :
    treeBranchVertices graph root neighbor =
      treeEdgeComponent graph neighbor root := by
  classical
  let deletedInc := graph.deleteIncidenceSet root
  let deletedEdge := graph.deleteEdges {s(neighbor, root)}
  have hmono : deletedInc ≤ deletedEdge := by
    intro x y hxy
    rw [SimpleGraph.deleteIncidenceSet_adj] at hxy
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy.1, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hedge
    simp only [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hxn, hyr⟩ | ⟨hxr, hyn⟩
    · exact hxy.2.2 hyr
    · exact hxy.2.1 hxr
  have hbridge : ¬deletedEdge.Reachable neighbor root := by
    intro h
    have hb : ¬deletedEdge.Reachable root neighbor := by
      have hb₀ : ¬(graph.deleteEdges {s(root, neighbor)}).Reachable root neighbor :=
        SimpleGraph.isBridge_iff.mp
          ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic)
            hneighbor)
      simpa only [deletedEdge, Sym2.eq_swap] using hb₀
    exact hb h.symm
  have hreverse {v : Node} (hreach : deletedEdge.Reachable neighbor v) :
      deletedInc.Reachable neighbor v := by
    have step {x y : Node} (hx : deletedInc.Reachable neighbor x)
        (hxy : deletedEdge.Adj x y) : deletedInc.Reachable neighbor y := by
      have hx' : deletedEdge.Reachable neighbor x := hx.mono hmono
      have hxne : x ≠ root := by
        intro h
        subst x
        exact hbridge hx'
      have hyne : y ≠ root := by
        intro h
        subst y
        exact hbridge (hx'.trans hxy.reachable)
      have hxyGraph : graph.Adj x y :=
        (SimpleGraph.deleteEdges_le _ : deletedEdge ≤ graph) hxy
      have hxyInc : deletedInc.Adj x y := by
        rw [SimpleGraph.deleteIncidenceSet_adj]
        exact ⟨hxyGraph, hxne, hyne⟩
      exact hx.trans hxyInc.reachable
    have walk_reachable {x y : Node} (p : deletedEdge.Walk x y) :
        deletedInc.Reachable neighbor x → deletedInc.Reachable neighbor y := by
      induction p with
      | nil => exact id
      | cons hxy p ih => exact fun hx => ih (step hx hxy)
    obtain ⟨p⟩ := hreach
    exact walk_reachable p .rfl
  ext v
  simp only [treeBranchVertices, treeEdgeComponent, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.mono hmono
  · exact hreverse

/-- Sum of squared branch sizes at a vertex, indexed by its neighbors. -/
noncomputable def treeBranchSquareSum {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (root : Node) : ℝ := by
  classical
  exact ∑ neighbor ∈ Finset.univ.filter (fun j => graph.Adj root j),
    ((treeBranchVertices graph root neighbor).card : ℝ) ^ 2

/-- The branches at a tree vertex partition all vertices except the root, so
their cardinalities sum to `N - 1`. -/
theorem sum_card_treeBranchVertices
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree) (root : Node) :
    (by
      classical
      exact ∑ neighbor ∈ Finset.univ.filter (fun j => graph.Adj root j),
        (treeBranchVertices graph root neighbor).card) =
        nodeCount Node - 1 := by
  classical
  let neighbors := Finset.univ.filter fun j => graph.Adj root j
  let deleted := graph.deleteIncidenceSet root
  have hcard (neighbor : Node) :
      (treeBranchVertices graph root neighbor).card =
        ∑ v, if deleted.Reachable neighbor v then 1 else 0 := by
    simp [treeBranchVertices, deleted]
  calc
    (∑ neighbor ∈ neighbors, (treeBranchVertices graph root neighbor).card) =
        ∑ neighbor ∈ neighbors, ∑ v,
          if deleted.Reachable neighbor v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro neighbor _
      exact hcard neighbor
    _ = ∑ v, ∑ neighbor ∈ neighbors,
          if deleted.Reachable neighbor v then 1 else 0 := by
      exact Finset.sum_comm
    _ = ∑ v, if v = root then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = root
      · subst v
        simp only [ite_eq_left]
        apply Finset.sum_eq_zero
        intro neighbor hneighbor
        have hn : graph.Adj root neighbor := by
          simpa [neighbors] using hneighbor
        have hnreach : ¬deleted.Reachable neighbor root := by
          simpa [deleted] using
            not_treeBranch_reachable_root graph root neighbor hn
        simp [hnreach]
      · obtain ⟨neighbor, hneighbor, hreach⟩ :=
          tree_exists_branch_neighbor graph htree root hv
        rw [ite_eq_right hv]
        calc
          (∑ other ∈ neighbors,
              if deleted.Reachable other v then 1 else 0) =
              (if deleted.Reachable neighbor v then 1 else 0) := by
            apply Finset.sum_eq_single neighbor
            · intro other hother hne
              have hotherAdj : graph.Adj root other := by
                simpa [neighbors] using hother
              have hnreach : ¬deleted.Reachable other v := by
                intro hotherReach
                apply hne
                exact tree_branch_neighbor_unique graph htree hotherAdj hneighbor
                  hotherReach hreach
              simp [hnreach]
            · simp [neighbors, hneighbor]
          _ = 1 := by simp [deleted, hreach]
    _ = nodeCount Node - 1 := by
      have hite (v : Node) :
          (if v = root then 0 else 1) = (if v ≠ root then 1 else 0) := by
        by_cases hv : v = root <;> simp [hv]
      simp_rw [hite]
      rw [Finset.sum_boole]
      rw [show (Finset.univ.filter fun v : Node => v ≠ root) =
          Finset.univ.erase root by
        ext v
        simp]
      rw [Finset.card_erase_of_mem (by simp)]
      rfl

/-- Exact incident-load formula for unique-path weights on a tree. -/
theorem tree_incidentLoad_eq_branch_formula
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (htree : graph.IsTree) (root : Node) :
    incidentLoad (treePathSystem htree).pathWeights root =
      2 * ((nodeCount Node : ℝ) - 1) -
        (2 / (nodeCount Node : ℝ)) * treeBranchSquareSum graph root := by
  classical
  let weights := (treePathSystem htree).pathWeights
  let neighbors := Finset.univ.filter fun neighbor => graph.Adj root neighbor
  have hweight (neighbor : Node) :
      weights root neighbor =
        if graph.Adj root neighbor then
          cutDemand (treeBranchVertices graph root neighbor) else 0 := by
    by_cases hneighbor : graph.Adj root neighbor
    · rw [ite_eq_left hneighbor]
      rw [weights.symmetric]
      change (treePathSystem htree).pathLoad neighbor root = _
      rw [treePathSystem_pathLoad_eq_cutDemand graph htree hneighbor.symm]
      rw [treeBranchVertices_eq_treeEdgeComponent graph htree hneighbor]
    · rw [ite_eq_right hneighbor]
      apply le_antisymm
      · apply le_of_not_gt
        intro hpos
        have hne : root ≠ neighbor := by
          intro h
          subst neighbor
          rw [weights.diagonal] at hpos
          linarith
        have hsupp : weights.supportGraph.Adj root neighbor :=
          ⟨hne, Or.inl hpos⟩
        have : graph.Adj root neighbor := by
          simpa [weights] using
            (PathSystem.pathWeights_supportedOn (treePathSystem htree) hsupp)
        exact hneighbor this
      · exact weights.nonnegative root neighbor
  have hnNat : 1 ≤ nodeCount Node := by
    exact Fintype.card_pos_iff.mpr htree.connected.nonempty
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hnNat)
  have hsumNat := sum_card_treeBranchVertices graph htree root
  have hsum :
      (∑ neighbor ∈ neighbors,
          ((treeBranchVertices graph root neighbor).card : ℝ)) =
        (nodeCount Node : ℝ) - 1 := by
    have hcast :
        ((∑ neighbor ∈ neighbors,
            (treeBranchVertices graph root neighbor).card : ℕ) : ℝ) =
          ((nodeCount Node - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsumNat
    simpa only [Nat.cast_sum, Nat.cast_sub hnNat, Nat.cast_one] using hcast
  have hexpand :
      (∑ neighbor ∈ neighbors,
          2 * ((treeBranchVertices graph root neighbor).card : ℝ) *
            ((nodeCount Node : ℝ) -
              (treeBranchVertices graph root neighbor).card)) =
        2 * (nodeCount Node : ℝ) *
            (∑ neighbor ∈ neighbors,
              ((treeBranchVertices graph root neighbor).card : ℝ)) -
          2 * (∑ neighbor ∈ neighbors,
            ((treeBranchVertices graph root neighbor).card : ℝ) ^ 2) := by
    calc
      _ = ∑ neighbor ∈ neighbors,
          (2 * (nodeCount Node : ℝ) *
              ((treeBranchVertices graph root neighbor).card : ℝ) -
            2 * ((treeBranchVertices graph root neighbor).card : ℝ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro neighbor _
        ring
      _ = _ := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfrac :
      (∑ neighbor ∈ neighbors,
          cutDemand (treeBranchVertices graph root neighbor)) =
        (2 * (nodeCount Node : ℝ) *
              (∑ neighbor ∈ neighbors,
                ((treeBranchVertices graph root neighbor).card : ℝ)) -
            2 * (∑ neighbor ∈ neighbors,
              ((treeBranchVertices graph root neighbor).card : ℝ) ^ 2)) /
          ((nodeCount Node : ℝ) ^ 2) := by
    unfold cutDemand
    rw [← Finset.sum_div, hexpand]
  unfold incidentLoad
  change (nodeCount Node : ℝ) * ∑ neighbor, weights root neighbor = _
  simp_rw [hweight]
  rw [← Finset.sum_filter]
  change (nodeCount Node : ℝ) *
      (∑ neighbor ∈ neighbors,
        cutDemand (treeBranchVertices graph root neighbor)) = _
  rw [hfrac, hsum]
  unfold treeBranchSquareSum
  change _ = 2 * ((nodeCount Node : ℝ) - 1) -
    (2 / (nodeCount Node : ℝ)) *
      ∑ neighbor ∈ neighbors,
        ((treeBranchVertices graph root neighbor).card : ℝ) ^ 2
  field_simp

/-- Optimal weights on the complete graph: `2/N^2` on each edge. -/
noncomputable def optimalCompleteWeights (Node : Type*) [Fintype Node] :
    EdgeWeights Node := by
  classical
  exact
    { weight := fun i j =>
        if i = j then 0 else 2 / ((nodeCount Node : ℝ) ^ 2)
      symmetric := by
        intro i j
        by_cases hij : i = j
        · subst j
          rfl
        · simp [hij, Ne.symm hij]
      nonnegative := by
        intro i j
        split
        · exact le_rfl
        · positivity
      diagonal := by simp }

/-- The optimal weights on the complete graph have full off-diagonal support. -/
theorem optimalCompleteWeights_supportGraph
    (Node : Type*) [Fintype Node] :
    (optimalCompleteWeights Node).supportGraph = (⊤ : SimpleGraph Node) := by
  classical
  ext i j
  simp only [EdgeWeights.supportGraph, SimpleGraph.fromRel_adj,
    optimalCompleteWeights, SimpleGraph.top_adj]
  constructor
  · intro _ hij
    subst j
    simp at *
  · intro hij
    refine ⟨hij, Or.inl ?_⟩
    simp only [ite_eq_right hij]
    have hn : (0 : ℝ) < nodeCount Node := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    positivity

/-- The optimal weights on the complete graph meet every cut demand exactly. -/
theorem cutCapacity_optimalCompleteWeights
    (Node : Type*) [Fintype Node] (cut : Finset Node) :
    cutCapacity (optimalCompleteWeights Node) cut = cutDemand cut := by
  classical
  have hweight (i : Node) (hi : i ∈ cut) (j : Node) (hj : j ∈ cutᶜ) :
      optimalCompleteWeights Node i j = 2 / ((nodeCount Node : ℝ) ^ 2) := by
    simp only [optimalCompleteWeights]
    rw [ite_eq_right]
    intro hij
    subst j
    have : i ∉ cut := by simpa using hj
    exact this hi
  rw [cutCapacity]
  calc
    ∑ i ∈ cut, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cut),
          optimalCompleteWeights Node i j =
        ∑ i ∈ cut, ∑ j ∈ cutᶜ,
          (2 / ((nodeCount Node : ℝ) ^ 2) : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr
            · ext j
              simp
            · intro j hj
              exact hweight i hi j hj
    _ = (cut.card : ℝ) * ((cutᶜ.card : ℝ) *
          (2 / ((nodeCount Node : ℝ) ^ 2))) := by simp
    _ = cutDemand cut := by
      rw [Finset.card_compl]
      rw [Nat.cast_sub (Finset.card_le_univ cut)]
      unfold cutDemand nodeCount
      ring

/-- The optimal weights on the complete graph meet every cut constraint with equality. -/
theorem optimalCompleteWeights_admissible
    (Node : Type*) [Fintype Node] :
    (optimalCompleteWeights Node).Admissible := by
  intro cut _ _
  rw [cutCapacity_optimalCompleteWeights]

private lemma cutCapacity_singleton
    {Node : Type*} [Fintype Node] (β : EdgeWeights Node) (i : Node) :
    cutCapacity β {i} = ∑ j, β i j := by
  classical
  unfold cutCapacity
  simp only [Finset.sum_singleton, Finset.mem_singleton]
  rw [Finset.filter_ne', Finset.sum_erase Finset.univ (β.diagonal i)]

private lemma admissible_incidentLoad_lower_bound
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (β : EdgeWeights Node) (hβ : β.Admissible) (i : Node) :
    2 - 2 / (nodeCount Node : ℝ) ≤ incidentLoad β i := by
  classical
  by_cases hcard : nodeCount Node = 1
  · simp only [incidentLoad, hcard, Nat.cast_one, one_mul]
    norm_num
    apply Finset.sum_nonneg
    intro j _
    exact β.nonnegative i j
  · have hproper : ({i} : Finset Node) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      simp only [Finset.card_singleton, Finset.card_univ] at hc
      exact hcard (by simpa [nodeCount] using hc.symm)
    have hcut := hβ {i} (by simp) hproper
    rw [cutCapacity_singleton] at hcut
    unfold cutDemand at hcut
    simp only [Finset.card_singleton] at hcut
    norm_num only [Nat.cast_one] at hcut
    have hn : (0 : ℝ) < nodeCount Node := by
      exact_mod_cast Fintype.card_pos
    unfold incidentLoad
    calc
      2 - 2 / (nodeCount Node : ℝ) =
          (nodeCount Node : ℝ) *
            ((2 * ((nodeCount Node : ℝ) - 1)) /
              ((nodeCount Node : ℝ) ^ 2)) := by
        field_simp
      _ ≤ (nodeCount Node : ℝ) * ∑ j, β i j :=
        mul_le_mul_of_nonneg_left hcut hn.le

/-- The optimal weights on the complete graph give each node incident load `2 - 2/N`. -/
theorem incidentLoad_optimalCompleteWeights
    {Node : Type*} [Fintype Node] (i : Node) :
    incidentLoad (optimalCompleteWeights Node) i =
      2 - 2 / (nodeCount Node : ℝ) := by
  classical
  have : Nonempty Node := ⟨i⟩
  rw [incidentLoad, ← cutCapacity_singleton, cutCapacity_optimalCompleteWeights]
  simp only [cutDemand, Finset.card_singleton, Nat.cast_one]
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

private lemma maxLoadObjective_optimalCompleteWeights_aux
    (Node : Type*) [Fintype Node] [Nonempty Node] :
    maxLoadObjective (optimalCompleteWeights Node) =
      2 - 2 / (nodeCount Node : ℝ) := by
  unfold maxLoadObjective
  simp_rw [incidentLoad_optimalCompleteWeights]
  simp

private lemma massObjective_optimalCompleteWeights_aux
    (Node : Type*) [Fintype Node] [Nonempty Node] :
    massObjective (optimalCompleteWeights Node) =
      2 - 2 / (nodeCount Node : ℝ) := by
  rw [massObjective_eq_average_incidentLoad]
  change average (fun i => incidentLoad (optimalCompleteWeights Node) i) = _
  simp [incidentLoad_optimalCompleteWeights]

/-- The optimal weights on the complete graph minimize the maximum incident load. -/
theorem optimalCompleteWeights_minimize_maxLoad
    (Node : Type*) [Fintype Node] [Nonempty Node] :
    (optimalCompleteWeights Node).MinimizesMaxLoadOn
      (⊤ : SimpleGraph Node) := by
  constructor
  · constructor
    · unfold EdgeWeights.SupportedOn
      rw [optimalCompleteWeights_supportGraph]
    · exact optimalCompleteWeights_admissible Node
  · intro γ hγ
    let i : Node := Classical.choice (inferInstance : Nonempty Node)
    have hoptimal : maxLoadObjective (optimalCompleteWeights Node) =
        2 - 2 / (nodeCount Node : ℝ) := by
      exact maxLoadObjective_optimalCompleteWeights_aux Node
    have hbdd : BddAbove (Set.range fun j ↦ incidentLoad γ j) :=
      Set.Finite.bddAbove (Set.finite_range _)
    calc
      maxLoadObjective (optimalCompleteWeights Node) =
          2 - 2 / (nodeCount Node : ℝ) := hoptimal
      _ ≤ incidentLoad γ i :=
        admissible_incidentLoad_lower_bound γ hγ.2 i
      _ ≤ maxLoadObjective γ :=
        le_csSup hbdd (Set.mem_range_self i)

/-- The optimal weights on the complete graph minimize the total edge weight. -/
theorem optimalCompleteWeights_minimize_mass
    (Node : Type*) [Fintype Node] [Nonempty Node] :
    (optimalCompleteWeights Node).MinimizesMassOn
      (⊤ : SimpleGraph Node) := by
  constructor
  · constructor
    · unfold EdgeWeights.SupportedOn
      rw [optimalCompleteWeights_supportGraph]
    · exact optimalCompleteWeights_admissible Node
  · intro γ hγ
    have hoptimal : massObjective (optimalCompleteWeights Node) =
        2 - 2 / (nodeCount Node : ℝ) := by
      exact massObjective_optimalCompleteWeights_aux Node
    rw [hoptimal, massObjective_eq_average_incidentLoad]
    unfold average
    have hn : (0 : ℝ) < nodeCount Node := by
      exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hn).2
    calc
      (2 - 2 / (nodeCount Node : ℝ)) * (nodeCount Node : ℝ) =
          ∑ _i : Node, (2 - 2 / (nodeCount Node : ℝ)) := by
        simp [nodeCount, mul_comm]
        ring
      _ ≤ ∑ i, incidentLoad γ i := by
        apply Finset.sum_le_sum
        intro i _
        exact admissible_incidentLoad_lower_bound γ hγ.2 i

/-- Both design factors for the optimal weights on the complete graph equal `3 - 2/N`. -/
theorem optimalComplete_factors
    (Node : Type*) [Fintype Node] [Nonempty Node] :
    1 + maxLoadObjective (optimalCompleteWeights Node) =
        3 - 2 / (nodeCount Node : ℝ) ∧
      1 + massObjective (optimalCompleteWeights Node) =
        3 - 2 / (nodeCount Node : ℝ) := by
  rw [maxLoadObjective_optimalCompleteWeights_aux, massObjective_optimalCompleteWeights_aux]
  constructor <;> ring

/-- The optimal weights on the complete graph give the same scale at every node. -/
theorem localScale_optimalCompleteWeights
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (i : Node) :
    localScale gradientBound (optimalCompleteWeights Node) i =
      gradientBound * (3 - 2 / (nodeCount Node : ℝ)) := by
  unfold localScale
  rw [incidentLoad_optimalCompleteWeights]
  ring

/-- The optimal weights on the complete graph have equal local and average scales. -/
theorem averageLocalScale_optimalCompleteWeights
    (Node : Type*) [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) :
    averageLocalScale gradientBound (optimalCompleteWeights Node) =
      gradientBound * (3 - 2 / (nodeCount Node : ℝ)) := by
  change average (fun i => localScale gradientBound (optimalCompleteWeights Node) i) = _
  simp [localScale_optimalCompleteWeights]

/-- A nonempty finite path graph is a tree. -/
theorem pathGraph_isTree_of_pos (n : ℕ) (hn : 0 < n) :
    (SimpleGraph.pathGraph n).IsTree := by
  classical
  let edgeOf : Fin (n - 1) → Sym2 (Fin n) := fun k =>
    s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩)
  have hedgeOf_injective : Function.Injective edgeOf := by
    intro k l h
    simp only [edgeOf, Sym2.eq_iff] at h
    rcases h with h | h
    · apply Fin.ext
      simpa using congrArg Fin.val h.1
    · have h₁ := congrArg Fin.val h.1
      have h₂ := congrArg Fin.val h.2
      simp at h₁ h₂
      omega
  have hedgeFinset :
      (SimpleGraph.pathGraph n).edgeFinset = Finset.univ.image edgeOf := by
    ext edge
    induction edge using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset]
      change (SimpleGraph.pathGraph n).Adj u v ↔ _
      rw [SimpleGraph.pathGraph_adj]
      constructor
      · intro huv
        rcases huv with huv | huv
        · have hu : u.val < n - 1 := by omega
          refine Finset.mem_image.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _, ?_⟩
          simp only [edgeOf, Sym2.eq_iff]
          left
          constructor
          · simp
          · apply Fin.ext
            simpa using huv
        · have hv : v.val < n - 1 := by omega
          refine Finset.mem_image.mpr ⟨⟨v.val, hv⟩, Finset.mem_univ _, ?_⟩
          simp only [edgeOf, Sym2.eq_iff]
          right
          constructor
          · simp
          · apply Fin.ext
            simpa using huv
      · intro himage
        have hex := Finset.mem_image.mp himage
        let k := Classical.choose hex
        have hk : edgeOf k = s(u, v) := (Classical.choose_spec hex).2
        have hk' := Sym2.eq_iff.mp hk
        rcases hk' with hk' | hk'
        · left
          have h₁ := congrArg Fin.val hk'.1
          have h₂ := congrArg Fin.val hk'.2
          simp at h₁ h₂
          omega
        · right
          have h₁ := congrArg Fin.val hk'.1
          have h₂ := congrArg Fin.val hk'.2
          simp at h₁ h₂
          omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have hnEq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [← hnEq]
    exact SimpleGraph.pathGraph_connected (n - 1)
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      hedgeFinset, Finset.card_image_of_injective _ hedgeOf_injective]
    simp
    omega

private lemma path_deleteIncidence_reachable_lt_iff
    {n : ℕ} (root : Fin n) {u v : Fin n}
    (hreach : ((SimpleGraph.pathGraph n).deleteIncidenceSet root).Reachable u v) :
    u.val < root.val ↔ v.val < root.val := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons u w v huw p ih =>
      have huw' := SimpleGraph.deleteIncidenceSet_adj.mp huw
      have hstep : u.val < root.val ↔ w.val < root.val := by
        rw [SimpleGraph.pathGraph_adj] at huw'
        rcases huw'.1 with h | h <;> omega
      exact hstep.trans ih

private lemma path_treeBranchVertices_eq_Iio
    {n : ℕ} (htree : (SimpleGraph.pathGraph n).IsTree)
    {root neighbor : Fin n} (hneighbor : neighbor.val + 1 = root.val) :
    treeBranchVertices (SimpleGraph.pathGraph n) root neighbor = Finset.Iio root := by
  classical
  have hadj : (SimpleGraph.pathGraph n).Adj root neighbor := by
    rw [SimpleGraph.pathGraph_adj]
    exact Or.inr hneighbor
  ext v
  simp only [treeBranchVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Iio]
  constructor
  · intro hreach
    exact (path_deleteIncidence_reachable_lt_iff root hreach).mp (by omega)
  · intro hv
    obtain ⟨other, hother, hreach⟩ :=
      tree_exists_branch_neighbor (v := v) (SimpleGraph.pathGraph n) htree root (by omega)
    have hotherCases := SimpleGraph.pathGraph_adj.mp hother
    have hotherEq : other = neighbor := by
      rcases hotherCases with hright | hleft
      · have hp := path_deleteIncidence_reachable_lt_iff root hreach
        have : ¬other.val < root.val := by omega
        exact (this (hp.mpr hv)).elim
      · apply Fin.ext
        omega
    simpa [hotherEq] using hreach

private lemma path_treeBranchVertices_eq_Ioi
    {n : ℕ} (htree : (SimpleGraph.pathGraph n).IsTree)
    {root neighbor : Fin n} (hneighbor : root.val + 1 = neighbor.val) :
    treeBranchVertices (SimpleGraph.pathGraph n) root neighbor = Finset.Ioi root := by
  classical
  have hadj : (SimpleGraph.pathGraph n).Adj root neighbor := by
    rw [SimpleGraph.pathGraph_adj]
    exact Or.inl hneighbor
  ext v
  simp only [treeBranchVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Ioi]
  constructor
  · intro hreach
    have hp := path_deleteIncidence_reachable_lt_iff root hreach
    have hvnot : ¬v.val < root.val := by
      intro hv
      exact (by omega : ¬neighbor.val < root.val) (hp.mpr hv)
    have hvne : v ≠ root := by
      intro hv
      subst v
      exact not_treeBranch_reachable_root (SimpleGraph.pathGraph n) root neighbor
        hadj hreach
    omega
  · intro hv
    obtain ⟨other, hother, hreach⟩ :=
      tree_exists_branch_neighbor (v := v) (SimpleGraph.pathGraph n) htree root (by omega)
    have hotherCases := SimpleGraph.pathGraph_adj.mp hother
    have hotherEq : other = neighbor := by
      rcases hotherCases with hright | hleft
      · apply Fin.ext
        omega
      · have hp := path_deleteIncidence_reachable_lt_iff root hreach
        have : other.val < root.val := by omega
        have : v.val < root.val := hp.mp this
        omega
    simpa [hotherEq] using hreach

private lemma path_treeBranchVertices_card
    {n : ℕ} (htree : (SimpleGraph.pathGraph n).IsTree)
    {root neighbor : Fin n}
    (hneighbor : (SimpleGraph.pathGraph n).Adj root neighbor) :
    (treeBranchVertices (SimpleGraph.pathGraph n) root neighbor).card =
      if neighbor.val < root.val then root.val else n - 1 - root.val := by
  rcases SimpleGraph.pathGraph_adj.mp hneighbor with hright | hleft
  · rw [ite_eq_right (by omega), path_treeBranchVertices_eq_Ioi htree hright]
    simp
  · rw [ite_eq_left (by omega), path_treeBranchVertices_eq_Iio htree hleft]
    simp

private lemma sum_fin_ite_predecessor
    {n : ℕ} (root : Fin n) (value : ℝ) :
    (∑ x : Fin n, if x.val + 1 = root.val then value else 0) =
      if root.val = 0 then 0 else value := by
  classical
  by_cases hzero : root.val = 0
  · rw [ite_eq_left hzero]
    apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hzero]
    let predecessor : Fin n := ⟨root.val - 1, by omega⟩
    calc
      (∑ x : Fin n, if x.val + 1 = root.val then value else 0) =
          (if predecessor.val + 1 = root.val then value else 0) := by
        apply Finset.sum_eq_single predecessor
        · intro x _ hx
          rw [ite_eq_right]
          intro heq
          apply hx
          apply Fin.ext
          dsimp only [predecessor]
          omega
        · simp
      _ = value := by
        rw [ite_eq_left]
        dsimp only [predecessor]
        omega

private lemma sum_fin_ite_successor
    {n : ℕ} (root : Fin n) (value : ℝ) :
    (∑ x : Fin n, if root.val + 1 = x.val then value else 0) =
      if root.val + 1 = n then 0 else value := by
  classical
  by_cases hlast : root.val + 1 = n
  · rw [ite_eq_left hlast]
    apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hlast]
    let successor : Fin n := ⟨root.val + 1, by omega⟩
    calc
      (∑ x : Fin n, if root.val + 1 = x.val then value else 0) =
          (if root.val + 1 = successor.val then value else 0) := by
        apply Finset.sum_eq_single successor
        · intro x _ hx
          rw [ite_eq_right]
          intro heq
          apply hx
          apply Fin.ext
          dsimp only [successor]
          omega
        · simp
      _ = value := by simp [successor]

private lemma path_treeBranchSquareSum_eq
    {n : ℕ} (htree : (SimpleGraph.pathGraph n).IsTree) (root : Fin n) :
    treeBranchSquareSum (SimpleGraph.pathGraph n) root =
      (root.val : ℝ) ^ 2 + ((n - 1 - root.val : ℕ) : ℝ) ^ 2 := by
  classical
  have hterm (neighbor : Fin n) :
      (if (SimpleGraph.pathGraph n).Adj root neighbor then
          ((treeBranchVertices (SimpleGraph.pathGraph n) root neighbor).card : ℝ) ^ 2
        else 0) =
        (if neighbor.val + 1 = root.val then (root.val : ℝ) ^ 2 else 0) +
          (if root.val + 1 = neighbor.val then
            ((n - 1 - root.val : ℕ) : ℝ) ^ 2 else 0) := by
    by_cases hleft : neighbor.val + 1 = root.val
    · have hadj : (SimpleGraph.pathGraph n).Adj root neighbor := by
        rw [SimpleGraph.pathGraph_adj]
        exact Or.inr hleft
      rw [ite_eq_left hadj, path_treeBranchVertices_card htree hadj,
        ite_eq_left (by omega), ite_eq_left hleft, ite_eq_right (by omega)]
      simp
    · by_cases hright : root.val + 1 = neighbor.val
      · have hadj : (SimpleGraph.pathGraph n).Adj root neighbor := by
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl hright
        rw [ite_eq_left hadj, path_treeBranchVertices_card htree hadj,
          ite_eq_right (by omega), ite_eq_right hleft, ite_eq_left hright]
        simp
      · have hadj : ¬(SimpleGraph.pathGraph n).Adj root neighbor := by
          rw [SimpleGraph.pathGraph_adj]
          tauto
        simp [hadj, hleft, hright]
  unfold treeBranchSquareSum
  rw [Finset.sum_filter]
  simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_predecessor,
    sum_fin_ite_successor]
  by_cases hzero : root.val = 0
  · rw [ite_eq_left hzero]
    by_cases hlast : root.val + 1 = n
    · rw [ite_eq_left hlast]
      have hnone : n = 1 := by omega
      simp [hzero, hnone]
    · rw [ite_eq_right hlast]
      simp [hzero]
  · rw [ite_eq_right hzero]
    by_cases hlast : root.val + 1 = n
    · rw [ite_eq_left hlast]
      have : n - 1 - root.val = 0 := by omega
      simp [this]
    · rw [ite_eq_right hlast]

private lemma sum_fin_val_sq (n : ℕ) :
    (∑ i : Fin n, (i.val : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  have hsum : ∀ m : ℕ,
      (∑ i ∈ Finset.range m, (i : ℝ) ^ 2) =
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) ^ 2) n]
  exact hsum n

private lemma sum_fin_reflected_val_sq (n : ℕ) :
    (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) ^ 2) =
      ∑ i : Fin n, (i.val : ℝ) ^ 2 := by
  calc
    (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) ^ 2) =
        ∑ i : Fin n, ((Fin.revPerm i).val : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hval : n - 1 - i.val = (Fin.revPerm i).val := by
        simp
        omega
      rw [hval]
    _ = ∑ i : Fin n, (i.val : ℝ) ^ 2 := by
      simpa only using
        (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val : ℝ) ^ 2))

/-- Canonical unique-path weights on the finite path graph. -/
noncomputable def canonicalPathWeights (n : ℕ)
    (htree : (SimpleGraph.pathGraph n).IsTree) : EdgeWeights (Fin n) :=
  (treePathSystem htree).pathWeights

private lemma canonicalPath_incidentLoad_eq
    (n : ℕ) (htree : (SimpleGraph.pathGraph n).IsTree) (root : Fin n) :
    incidentLoad (canonicalPathWeights n htree) root =
      2 * ((n : ℝ) - 1) -
        (2 / (n : ℝ)) *
          ((root.val : ℝ) ^ 2 + ((n - 1 - root.val : ℕ) : ℝ) ^ 2) := by
  change incidentLoad (treePathSystem htree).pathWeights root = _
  rw [tree_incidentLoad_eq_branch_formula (SimpleGraph.pathGraph n) htree root,
    path_treeBranchSquareSum_eq htree root]
  simp [nodeCount]

/-- Exact average factor for canonical path weights. -/
theorem canonicalPath_massFactor
    (n : ℕ) (hn : 1 ≤ n) (htree : (SimpleGraph.pathGraph n).IsTree) :
    1 + massObjective (canonicalPathWeights n htree) =
      1 + 2 * (((n : ℝ) ^ 2 - 1) / (3 * (n : ℝ))) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hinc (root : Fin n) :
      incidentLoad (canonicalPathWeights n htree) root =
        2 * ((n : ℝ) - 1) -
          (2 / (n : ℝ)) *
            ((root.val : ℝ) ^ 2 + ((n - 1 - root.val : ℕ) : ℝ) ^ 2) := by
    change incidentLoad (treePathSystem htree).pathWeights root = _
    rw [tree_incidentLoad_eq_branch_formula (SimpleGraph.pathGraph n) htree root,
      path_treeBranchSquareSum_eq htree root]
    simp [nodeCount]
  have hnreal : (n : ℝ) ≠ 0 := by positivity
  rw [massObjective_eq_average_incidentLoad]
  unfold average
  simp_rw [hinc]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    sum_fin_reflected_val_sq, sum_fin_val_sq]
  simp only [nodeCount, Fintype.card_fin]
  field_simp
  ring

/-- Exact maximum factor for an even path. -/
theorem canonicalPath_even_maxFactor
    (k : ℕ) (hk : 1 ≤ k)
    (htree : (SimpleGraph.pathGraph (2 * k)).IsTree) :
    1 + maxLoadObjective (canonicalPathWeights (2 * k) htree) =
      (((2 * k : ℕ) : ℝ) + 1 - 2 / ((2 * k : ℕ) : ℝ)) := by
  let target : ℝ := (2 * k : ℕ) - 2 / ((2 * k : ℕ) : ℝ)
  have hn : (((2 * k : ℕ) : ℝ)) ≠ 0 := by positivity
  have hupper (root : Fin (2 * k)) :
      incidentLoad (canonicalPathWeights (2 * k) htree) root ≤ target := by
    have hright :
        (((2 * k - 1 - root.val : ℕ) : ℝ)) =
          ((2 * k : ℕ) : ℝ) - 1 - (root.val : ℝ) := by
      rw [Nat.cast_sub (by omega : root.val ≤ 2 * k - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      ring
    have hsq :
        ((k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2) ≤
          (root.val : ℝ) ^ 2 +
            (2 * (k : ℝ) - 1 - (root.val : ℝ)) ^ 2 := by
      have hkminusCast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk]
        norm_num
      rcases (show root.val ≤ k - 1 ∨ k ≤ root.val by omega) with hleft | hright'
      · have hxleft : (root.val : ℝ) ≤ (k : ℝ) - 1 := by
          have : (root.val : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hleft
          simpa [hkminusCast] using this
        have hxk : (root.val : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (show root.val ≤ k by omega)
        have hx₁ : (root.val : ℝ) - ((k : ℝ) - 1) ≤ 0 := by linarith
        have hx₂ : (root.val : ℝ) - (k : ℝ) ≤ 0 := by linarith
        have hprod := mul_nonneg_of_nonpos_of_nonpos hx₁ hx₂
        nlinarith
      · have hxleft : (k : ℝ) - 1 ≤ (root.val : ℝ) := by
          have : ((k - 1 : ℕ) : ℝ) ≤ (root.val : ℝ) := by
            exact_mod_cast (show k - 1 ≤ root.val by omega)
          simpa [hkminusCast] using this
        have hxk : (k : ℝ) ≤ (root.val : ℝ) := by exact_mod_cast hright'
        have hx₁ : 0 ≤ (root.val : ℝ) - ((k : ℝ) - 1) := by linarith
        have hx₂ : 0 ≤ (root.val : ℝ) - (k : ℝ) := by linarith
        have hprod := mul_nonneg hx₁ hx₂
        nlinarith
    have hsq' :
        ((k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2) ≤
          (root.val : ℝ) ^ 2 +
            (((2 * k : ℕ) : ℝ) - 1 - (root.val : ℝ)) ^ 2 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsq
    have hscale : 0 ≤ 2 / (((2 * k : ℕ) : ℝ)) := by positivity
    have hboundary :
        2 * ((((2 * k : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k : ℕ) : ℝ))) *
              ((k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2) = target := by
      dsimp only [target]
      push_cast
      field_simp
      ring
    calc
      incidentLoad (canonicalPathWeights (2 * k) htree) root =
          2 * ((((2 * k : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k : ℕ) : ℝ))) *
              ((root.val : ℝ) ^ 2 +
                (((2 * k : ℕ) : ℝ) - 1 - (root.val : ℝ)) ^ 2) := by
        rw [canonicalPath_incidentLoad_eq, hright]
      _ ≤ 2 * ((((2 * k : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k : ℕ) : ℝ))) *
              ((k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2) := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsq' hscale) _
      _ = target := hboundary
  let center : Fin (2 * k) := ⟨k - 1, by omega⟩
  have hcenter :
      incidentLoad (canonicalPathWeights (2 * k) htree) center = target := by
    rw [canonicalPath_incidentLoad_eq]
    dsimp only [center, target]
    have hsub : 2 * k - 1 - (k - 1) = k := by omega
    rw [hsub]
    rw [Nat.cast_sub hk]
    push_cast
    field_simp
    ring
  have hbdd : BddAbove
      (Set.range fun root : Fin (2 * k) =>
        incidentLoad (canonicalPathWeights (2 * k) htree) root) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hmax : maxLoadObjective (canonicalPathWeights (2 * k) htree) = target := by
    unfold maxLoadObjective
    apply le_antisymm
    · apply csSup_le ⟨_, Set.mem_range_self center⟩
      rintro _ ⟨root, rfl⟩
      exact hupper root
    · rw [← hcenter]
      exact le_csSup hbdd (Set.mem_range_self center)
  rw [hmax]
  dsimp only [target]
  ring

/-- Exact maximum factor for an odd path. -/
theorem canonicalPath_odd_maxFactor
    (k : ℕ)
    (htree : (SimpleGraph.pathGraph (2 * k + 1)).IsTree) :
    1 + maxLoadObjective (canonicalPathWeights (2 * k + 1) htree) =
      (((2 * k + 1 : ℕ) : ℝ) + 1 -
        1 / ((2 * k + 1 : ℕ) : ℝ)) := by
  let target : ℝ := (2 * k + 1 : ℕ) - 1 / ((2 * k + 1 : ℕ) : ℝ)
  have hn : (((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hupper (root : Fin (2 * k + 1)) :
      incidentLoad (canonicalPathWeights (2 * k + 1) htree) root ≤ target := by
    have hright :
        (((2 * k + 1 - 1 - root.val : ℕ) : ℝ)) =
          ((2 * k + 1 : ℕ) : ℝ) - 1 - (root.val : ℝ) := by
      rw [Nat.cast_sub (by omega : root.val ≤ 2 * k + 1 - 1),
        Nat.cast_sub (by omega : 1 ≤ 2 * k + 1)]
      push_cast
      ring
    have hsq :
        2 * (k : ℝ) ^ 2 ≤
          (root.val : ℝ) ^ 2 +
            (2 * (k : ℝ) - (root.val : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((root.val : ℝ) - (k : ℝ))]
    have hsq' :
        2 * (k : ℝ) ^ 2 ≤
          (root.val : ℝ) ^ 2 +
            (((2 * k + 1 : ℕ) : ℝ) - 1 - (root.val : ℝ)) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
        add_sub_cancel_right] using hsq
    have hscale : 0 ≤ 2 / (((2 * k + 1 : ℕ) : ℝ)) := by positivity
    have hboundary :
        2 * ((((2 * k + 1 : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k + 1 : ℕ) : ℝ))) * (2 * (k : ℝ) ^ 2) =
          target := by
      dsimp only [target]
      push_cast
      field_simp
      ring
    calc
      incidentLoad (canonicalPathWeights (2 * k + 1) htree) root =
          2 * ((((2 * k + 1 : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k + 1 : ℕ) : ℝ))) *
              ((root.val : ℝ) ^ 2 +
                (((2 * k + 1 : ℕ) : ℝ) - 1 - (root.val : ℝ)) ^ 2) := by
        rw [canonicalPath_incidentLoad_eq, hright]
      _ ≤ 2 * ((((2 * k + 1 : ℕ) : ℝ)) - 1) -
            (2 / (((2 * k + 1 : ℕ) : ℝ))) * (2 * (k : ℝ) ^ 2) := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsq' hscale) _
      _ = target := hboundary
  let center : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hcenter :
      incidentLoad (canonicalPathWeights (2 * k + 1) htree) center = target := by
    rw [canonicalPath_incidentLoad_eq]
    dsimp only [center, target]
    have hsub : 2 * k + 1 - 1 - k = k := by omega
    rw [hsub]
    push_cast
    field_simp
    ring
  have hbdd : BddAbove
      (Set.range fun root : Fin (2 * k + 1) =>
        incidentLoad (canonicalPathWeights (2 * k + 1) htree) root) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hmax : maxLoadObjective (canonicalPathWeights (2 * k + 1) htree) = target := by
    unfold maxLoadObjective
    apply le_antisymm
    · apply csSup_le ⟨_, Set.mem_range_self center⟩
      rintro _ ⟨root, rfl⟩
      exact hupper root
    · rw [← hcenter]
      exact le_csSup hbdd (Set.mem_range_self center)
  rw [hmax]
  dsimp only [target]
  ring

/-- Canonical unique-path weights on a star centered at `center`. -/
noncomputable def canonicalStarWeights {Node : Type*} [Fintype Node]
    (center : Node) : EdgeWeights Node :=
  (treePathSystem (SimpleGraph.isTree_starGraph center)).pathWeights

private lemma star_treeBranchSquareSum_center
    {Node : Type*} [Fintype Node] (center : Node) :
    treeBranchSquareSum (SimpleGraph.starGraph center) center =
      (nodeCount Node : ℝ) - 1 := by
  classical
  have hdelete :
      (SimpleGraph.starGraph center).deleteIncidenceSet center = ⊥ := by
    ext x y
    simp only [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.starGraph_adj,
      SimpleGraph.bot_adj, iff_false]
    aesop
  have hbranch (neighbor : Node) :
      treeBranchVertices (SimpleGraph.starGraph center) center neighbor =
        {neighbor} := by
    ext v
    simp [treeBranchVertices, hdelete, eq_comm]
  unfold treeBranchSquareSum
  simp_rw [hbranch]
  simp [SimpleGraph.starGraph_adj, eq_comm, nodeCount]
  rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ center),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨center⟩)]
  norm_num

private lemma star_treeBranchSquareSum_leaf
    {Node : Type*} [Fintype Node] (center root : Node) (hroot : root ≠ center) :
    treeBranchSquareSum (SimpleGraph.starGraph center) root =
      ((nodeCount Node : ℝ) - 1) ^ 2 := by
  classical
  have hadj : (SimpleGraph.starGraph center).Adj root center := by
    exact SimpleGraph.starGraph_center_adj' hroot.symm
  have hbranch :
      treeBranchVertices (SimpleGraph.starGraph center) root center =
        Finset.univ.erase root := by
    ext v
    simp only [treeBranchVertices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hreach hv
      subst v
      exact not_treeBranch_reachable_root (SimpleGraph.starGraph center)
        root center hadj hreach
    · intro hv
      by_cases hcenter : v = center
      · subst v
        exact .rfl
      · have hcv : (SimpleGraph.starGraph center).Adj center v :=
          SimpleGraph.starGraph_center_adj (fun h => hcenter h.symm)
        have hcv' :
            ((SimpleGraph.starGraph center).deleteIncidenceSet root).Adj center v := by
          rw [SimpleGraph.deleteIncidenceSet_adj]
          exact ⟨hcv, hroot.symm, hv⟩
        exact hcv'.reachable
  unfold treeBranchSquareSum
  refine (Finset.sum_eq_single center ?_ ?_).trans ?_
  · intro neighbor hneighbor hne
    have hneighborAdj : (SimpleGraph.starGraph center).Adj root neighbor := by
      simpa using hneighbor
    have : neighbor = center := by
      rw [SimpleGraph.starGraph_adj] at hneighborAdj
      exact hneighborAdj.2.resolve_left hroot
    exact (hne this).elim
  · intro hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    exact (hnot hadj).elim
  · rw [hbranch, Finset.card_erase_of_mem (Finset.mem_univ root),
      Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨center⟩)]
    simp [nodeCount]

private lemma canonicalStar_incidentLoad_center
    {Node : Type*} [Fintype Node] (center : Node) :
    incidentLoad (canonicalStarWeights center) center =
      2 * ((nodeCount Node : ℝ) - 1) ^ 2 / (nodeCount Node : ℝ) := by
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨center⟩).ne'
  change incidentLoad
    (treePathSystem (SimpleGraph.isTree_starGraph center)).pathWeights center = _
  rw [tree_incidentLoad_eq_branch_formula (SimpleGraph.starGraph center)
    (SimpleGraph.isTree_starGraph center) center,
    star_treeBranchSquareSum_center]
  field_simp

private lemma canonicalStar_incidentLoad_leaf
    {Node : Type*} [Fintype Node] (center root : Node) (hroot : root ≠ center) :
    incidentLoad (canonicalStarWeights center) root =
      2 * ((nodeCount Node : ℝ) - 1) / (nodeCount Node : ℝ) := by
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨center⟩).ne'
  change incidentLoad
    (treePathSystem (SimpleGraph.isTree_starGraph center)).pathWeights root = _
  rw [tree_incidentLoad_eq_branch_formula (SimpleGraph.starGraph center)
    (SimpleGraph.isTree_starGraph center) root,
    star_treeBranchSquareSum_leaf center root hroot]
  field_simp
  ring

/-- Exact maximum factor for canonical star weights. -/
theorem canonicalStar_maxFactor
    {Node : Type*} [Fintype Node] (center : Node) :
    1 + maxLoadObjective (canonicalStarWeights center) =
      1 + 2 * ((nodeCount Node : ℝ) - 1) ^ 2 /
        (nodeCount Node : ℝ) := by
  let _ : Nonempty Node := ⟨center⟩
  let target := 2 * ((nodeCount Node : ℝ) - 1) ^ 2 /
    (nodeCount Node : ℝ)
  have hnpos : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hupper (root : Node) :
      incidentLoad (canonicalStarWeights center) root ≤ target := by
    by_cases hroot : root = center
    · subst root
      simpa [target] using (canonicalStar_incidentLoad_center center).le
    · rw [canonicalStar_incidentLoad_leaf center root hroot]
      let _ : Nontrivial Node := ⟨⟨root, center, hroot⟩⟩
      have hcard : (2 : ℝ) ≤ nodeCount Node := by
        exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Node)
      apply (div_le_div_iff_of_pos_right hnpos).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hcard) (sub_nonneg.mpr hcard)]
  have hbdd : BddAbove
      (Set.range fun root : Node => incidentLoad (canonicalStarWeights center) root) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hmax : maxLoadObjective (canonicalStarWeights center) = target := by
    unfold maxLoadObjective
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨root, rfl⟩
      exact hupper root
    · calc
        target = incidentLoad (canonicalStarWeights center) center := by
          simpa [target] using (canonicalStar_incidentLoad_center center).symm
        _ ≤ sSup (Set.range fun i => incidentLoad (canonicalStarWeights center) i) :=
          le_csSup hbdd (Set.mem_range_self center)
  rw [hmax]

/-- Exact average factor for canonical star weights. -/
theorem canonicalStar_massFactor
    {Node : Type*} [Fintype Node] (center : Node) :
    1 + massObjective (canonicalStarWeights center) =
      1 + 4 * ((nodeCount Node : ℝ) - 1) ^ 2 /
        ((nodeCount Node : ℝ) ^ 2) := by
  classical
  let _ : Nonempty Node := ⟨center⟩
  have hnpos : 0 < (nodeCount Node : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum :
      (∑ root : Node, incidentLoad (canonicalStarWeights center) root) =
        (nodeCount Node - 1 : ℕ) *
            (2 * ((nodeCount Node : ℝ) - 1) / (nodeCount Node : ℝ)) +
          2 * ((nodeCount Node : ℝ) - 1) ^ 2 / (nodeCount Node : ℝ) := by
    calc
      (∑ root : Node, incidentLoad (canonicalStarWeights center) root) =
          (∑ root ∈ (Finset.univ.erase center),
              incidentLoad (canonicalStarWeights center) root) +
            incidentLoad (canonicalStarWeights center) center :=
        (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ center)).symm
      _ = (∑ _root ∈ (Finset.univ.erase center),
              2 * ((nodeCount Node : ℝ) - 1) / (nodeCount Node : ℝ)) +
            2 * ((nodeCount Node : ℝ) - 1) ^ 2 / (nodeCount Node : ℝ) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro root hroot
          rw [canonicalStar_incidentLoad_leaf center root
            (Finset.ne_of_mem_erase hroot)]
        · exact canonicalStar_incidentLoad_center center
      _ = (nodeCount Node - 1 : ℕ) *
              (2 * ((nodeCount Node : ℝ) - 1) / (nodeCount Node : ℝ)) +
            2 * ((nodeCount Node : ℝ) - 1) ^ 2 / (nodeCount Node : ℝ) := by
        rw [Finset.sum_const]
        simp only [Finset.card_erase_of_mem (Finset.mem_univ center),
          Finset.card_univ, nsmul_eq_mul, nodeCount]
  rw [massObjective_eq_average_incidentLoad]
  unfold average
  rw [hsum]
  rw [Nat.cast_sub (by
    change 1 ≤ Fintype.card Node
    exact Fintype.card_pos)]
  field_simp
  ring

/-- Number of vertices adjacent to `i`, expressed without a decidable
adjacency parameter. -/
def vertexDegree {Node : Type*} (graph : SimpleGraph Node) (i : Node) : ℕ :=
  (graph.neighborSet i).ncard

/-- Maximum vertex degree, coerced to a real number for scale formulas. -/
noncomputable def maximumDegree {Node : Type*} (graph : SimpleGraph Node) : ℝ :=
  sSup (Set.range fun i => (vertexDegree graph i : ℝ))

/-- Number of undirected edges in a finite graph. -/
def edgeCount {Node : Type*} (graph : SimpleGraph Node) : ℕ :=
  graph.edgeSet.ncard

private lemma sum_adjacent_const_eq
    {Node : Type*} [Fintype Node] (graph : SimpleGraph Node) [DecidableRel graph.Adj]
    (i : Node) (c : ℝ) :
    (∑ j, if graph.Adj i j then c else 0) = c * (vertexDegree graph i : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  unfold vertexDegree
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext j
  simp

private lemma sum_vertexDegree_eq_twice_edgeCount
    {Node : Type*} [Fintype Node] (graph : SimpleGraph Node) :
    (∑ i, (vertexDegree graph i : ℝ)) = 2 * (edgeCount graph : ℝ) := by
  classical
  have hdegree (i : Node) : vertexDegree graph i = graph.degree i := by
    unfold vertexDegree SimpleGraph.degree SimpleGraph.neighborFinset
    rw [Set.ncard_eq_toFinset_card']
  have hedgeCount : edgeCount graph = graph.edgeFinset.card := by
    unfold edgeCount SimpleGraph.edgeFinset
    rw [Set.ncard_eq_toFinset_card']
  simp_rw [hdegree]
  rw [hedgeCount]
  exact_mod_cast graph.sum_degrees_eq_twice_card_edges

/-- Canonical path weights activate exactly the `n-1` path edges. -/
theorem canonicalPath_activeEdgeCount
    (n : ℕ) (hn : 1 ≤ n) (htree : (SimpleGraph.pathGraph n).IsTree) :
    edgeCount (canonicalPathWeights n htree).supportGraph = n - 1 := by
  classical
  rw [show (canonicalPathWeights n htree).supportGraph =
      SimpleGraph.pathGraph n by
    exact tree_pathWeights_supportGraph (SimpleGraph.pathGraph n) htree]
  unfold edgeCount
  calc
    (SimpleGraph.pathGraph n).edgeSet.ncard =
        (SimpleGraph.pathGraph n).edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext edge
      simp [SimpleGraph.edgeFinset]
    _ = n - 1 := by
      have h := htree.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega

/-- Canonical star weights activate exactly the `N-1` spokes. -/
theorem canonicalStar_activeEdgeCount
    {Node : Type*} [Fintype Node] (center : Node) :
    edgeCount (canonicalStarWeights center).supportGraph =
      nodeCount Node - 1 := by
  classical
  let htree := SimpleGraph.isTree_starGraph center
  rw [show (canonicalStarWeights center).supportGraph =
      SimpleGraph.starGraph center by
    exact tree_pathWeights_supportGraph (SimpleGraph.starGraph center) htree]
  unfold edgeCount nodeCount
  calc
    (SimpleGraph.starGraph center).edgeSet.ncard =
        (SimpleGraph.starGraph center).edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext edge
      simp [SimpleGraph.edgeFinset]
    _ = Fintype.card Node - 1 := by
      have h := htree.card_edgeFinset
      omega

/-- The optimal weights on the complete graph activate all `N choose 2` pairs. -/
theorem optimalComplete_activeEdgeCount
    (Node : Type*) [Fintype Node] :
    edgeCount (optimalCompleteWeights Node).supportGraph =
      (nodeCount Node).choose 2 := by
  classical
  rw [optimalCompleteWeights_supportGraph]
  unfold edgeCount nodeCount
  calc
    (SimpleGraph.edgeSet (⊤ : SimpleGraph Node)).ncard =
        (SimpleGraph.edgeFinset (⊤ : SimpleGraph Node)).card := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext edge
      simp [SimpleGraph.edgeFinset]
    _ = (Fintype.card Node).choose 2 :=
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Node)

/-- Universal half-edge weights have exactly the communication graph as
positive support. -/
theorem halfGraphWeights_supportGraph
    {Node : Type*} (graph : SimpleGraph Node) :
    (halfGraphWeights graph).supportGraph = graph := by
  classical
  ext i j
  simp only [EdgeWeights.supportGraph, SimpleGraph.fromRel_adj,
    halfGraphWeights]
  constructor
  · rintro ⟨_, hpos | hpos⟩
    · by_contra hadj
      simp [hadj] at hpos
    · exact (by
        by_contra hadj
        simp [graph.adj_comm, hadj] at hpos)
  · intro hadj
    exact ⟨hadj.ne, Or.inl (by simp [hadj])⟩

/-- Exact nodewise incident load of the universal half-edge construction. -/
theorem incidentLoad_halfGraphWeights
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (i : Node) :
    incidentLoad (halfGraphWeights graph) i =
      (nodeCount Node : ℝ) * (vertexDegree graph i : ℝ) / 2 := by
  classical
  unfold incidentLoad
  simp only [halfGraphWeights]
  rw [sum_adjacent_const_eq]
  ring

/-- Exact maximum factor of the universal half-edge construction. -/
theorem halfGraphWeights_maxFactor
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (graph : SimpleGraph Node) :
    1 + maxLoadObjective (halfGraphWeights graph) =
      1 + (nodeCount Node : ℝ) * maximumDegree graph / 2 := by
  have hdegreeBdd :
      BddAbove (Set.range fun i ↦ (vertexDegree graph i : ℝ)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hloadBdd : BddAbove
      (Set.range fun i ↦ incidentLoad (halfGraphWeights graph) i) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hmaxAttained :
      ∃ i, (vertexDegree graph i : ℝ) = maximumDegree graph := by
    rw [maximumDegree]
    obtain ⟨i, hi⟩ :=
      Set.Nonempty.csSup_mem (Set.range_nonempty _)
        (Set.finite_range fun i ↦ (vertexDegree graph i : ℝ))
    exact ⟨i, hi⟩
  congr 1
  unfold maxLoadObjective
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    change incidentLoad (halfGraphWeights graph) i ≤ _
    rw [incidentLoad_halfGraphWeights]
    have hi : (vertexDegree graph i : ℝ) ≤ maximumDegree graph :=
      le_csSup hdegreeBdd (Set.mem_range_self i)
    gcongr
  · obtain ⟨i, hi⟩ := hmaxAttained
    calc
      (nodeCount Node : ℝ) * maximumDegree graph / 2 =
          incidentLoad (halfGraphWeights graph) i := by
        rw [incidentLoad_halfGraphWeights, hi]
      _ ≤ sSup (Set.range fun i ↦
          incidentLoad (halfGraphWeights graph) i) :=
        le_csSup hloadBdd (Set.mem_range_self i)

/-- Exact average factor of the universal half-edge construction. -/
theorem halfGraphWeights_massFactor
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) :
    1 + massObjective (halfGraphWeights graph) =
      1 + (edgeCount graph : ℝ) := by
  classical
  cases isEmpty_or_nonempty Node with
  | inl hempty =>
      let _ : IsEmpty Node := hempty
      have hbottom : graph = ⊥ := by
        ext i
        exact isEmptyElim i
      rw [hbottom]
      simp [massObjective, totalEdgeMass, halfGraphWeights, edgeCount]
  | inr hnonempty =>
      rw [@massObjective_eq_average_incidentLoad Node inferInstance hnonempty]
      unfold average
      simp_rw [incidentLoad_halfGraphWeights]
      have hn : (nodeCount Node : ℝ) ≠ 0 := by
        exact_mod_cast @Fintype.card_ne_zero Node inferInstance hnonempty
      have hterm (i : Node) :
          (nodeCount Node : ℝ) * (vertexDegree graph i : ℝ) / 2 =
            ((nodeCount Node : ℝ) / 2) * (vertexDegree graph i : ℝ) := by
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_vertexDegree_eq_twice_edgeCount]
      field_simp

/-- Universal half-edge local scales are degree-dependent exactly as in the
paper. -/
theorem localScale_halfGraphWeights
    {Node : Type*} [Fintype Node]
    (gradientBound : ℝ) (graph : SimpleGraph Node) (i : Node) :
    localScale gradientBound (halfGraphWeights graph) i =
      gradientBound *
        (1 + (nodeCount Node : ℝ) * (vertexDegree graph i : ℝ) / 2) := by
  unfold localScale
  rw [incidentLoad_halfGraphWeights]

/-- Universal half-edge average scale is `G(1+|E|)`. -/
theorem averageLocalScale_halfGraphWeights
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (gradientBound : ℝ) (graph : SimpleGraph Node) :
    averageLocalScale gradientBound (halfGraphWeights graph) =
      gradientBound * (1 + (edgeCount graph : ℝ)) := by
  rw [averageLocalScale_eq_totalEdgeMass]
  change gradientBound * (1 + massObjective (halfGraphWeights graph)) = _
  rw [halfGraphWeights_massFactor]

/-! ## Supplementary expansion certificates

The paper mentions expansion-based weights as an alternative construction;
the results below make that comparison precise.
-/

/-- Number of graph edges crossing a vertex cut, counted once from the cut
side. -/
noncomputable def cutEdgeCount {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (cut : Finset Node) : ℕ := by
  classical
  exact ∑ i ∈ cut,
    (Finset.univ.filter fun j => j ∉ cut ∧ graph.Adj i j).card

/-- Finite edge expansion `h_E(G)`. -/
noncomputable def edgeExpansion {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) : ℝ :=
  sInf {ratio : ℝ | ∃ cut : Finset Node,
    cut.Nonempty ∧ 2 * cut.card ≤ nodeCount Node ∧
      ratio = (cutEdgeCount graph cut : ℝ) / (cut.card : ℝ)}

/-- Edge expansion is at most the boundary-to-volume ratio of every eligible
cut. -/
theorem edgeExpansion_le_cutRatio
    {Node : Type*} [Fintype Node] (graph : SimpleGraph Node)
    (cut : Finset Node) (hcut : cut.Nonempty)
    (hsmall : 2 * cut.card ≤ nodeCount Node) :
    edgeExpansion graph ≤
      (cutEdgeCount graph cut : ℝ) / (cut.card : ℝ) := by
  unfold edgeExpansion
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro ratio ⟨candidate, hc, _, rfl⟩
    positivity
  · exact ⟨cut, hcut, hsmall, rfl⟩

/-- A connected finite graph with at least two vertices has positive edge
expansion. -/
theorem edgeExpansion_pos
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hgraph : graph.Connected)
    (hcard : 2 ≤ nodeCount Node) :
    0 < edgeExpansion graph := by
  classical
  let ratios : Set ℝ := {ratio : ℝ | ∃ cut : Finset Node,
    cut.Nonempty ∧ 2 * cut.card ≤ nodeCount Node ∧
      ratio = (cutEdgeCount graph cut : ℝ) / (cut.card : ℝ)}
  have hfinite : ratios.Finite := by
    apply Set.Finite.subset
      (Set.finite_range fun cut : Finset Node ↦
        (cutEdgeCount graph cut : ℝ) / (cut.card : ℝ))
    rintro ratio ⟨cut, _, _, rfl⟩
    exact Set.mem_range_self cut
  let root : Node := Classical.choice hgraph.nonempty
  have hnonempty : ratios.Nonempty := by
    refine ⟨(cutEdgeCount graph {root} : ℝ) / (({root} : Finset Node).card : ℝ),
      ⟨{root}, by simp, ?_, rfl⟩⟩
    simpa [nodeCount] using hcard
  have hcrossing (cut : Finset Node) (hnonempty : cut.Nonempty)
      (hproper : cut ≠ Finset.univ) :
      ∃ i ∈ cut, ∃ j ∉ cut, graph.Adj i j := by
    obtain ⟨u, hu⟩ := hnonempty
    have houtside : ∃ v, v ∉ cut := by
      by_contra h
      push Not at h
      exact hproper (Finset.eq_univ_of_forall h)
    obtain ⟨v, hv⟩ := houtside
    obtain ⟨walk⟩ := hgraph u v
    have walkCrossing {x y : Node} (w : graph.Walk x y)
        (hx : x ∈ cut) (hy : y ∉ cut) :
        ∃ i ∈ cut, ∃ j ∉ cut, s(i, j) ∈ w.edges := by
      induction w with
      | nil => exact (hy hx).elim
      | @cons x z y hxz tail ih =>
          by_cases hz : z ∈ cut
          · obtain ⟨i, hi, j, hj, hedge⟩ := ih hz hy
            exact ⟨i, hi, j, hj, by simp [hedge]⟩
          · exact ⟨x, hx, z, hz, by simp⟩
    obtain ⟨i, hi, j, hj, hedge⟩ := walkCrossing walk hu hv
    exact ⟨i, hi, j, hj, walk.adj_of_mem_edges hedge⟩
  unfold edgeExpansion
  change 0 < sInf ratios
  rw [hfinite.lt_csInf_iff hnonempty]
  intro ratio hratio
  obtain ⟨cut, hcut, hsmall, rfl⟩ := hratio
  have hproper : cut ≠ Finset.univ := by
    intro heq
    have himpossible : 2 * Fintype.card Node ≤ Fintype.card Node := by
      simpa [heq, nodeCount] using hsmall
    have hcard' : 2 ≤ Fintype.card Node := by
      simpa [nodeCount] using hcard
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := hcrossing cut hcut hproper
  have hjmem : j ∈ Finset.univ.filter (fun j ↦ j ∉ cut ∧ graph.Adj i j) := by
    simp [hj, hij]
  have hinner : 0 <
      (Finset.univ.filter (fun j ↦ j ∉ cut ∧ graph.Adj i j)).card :=
    Finset.card_pos.mpr ⟨j, hjmem⟩
  have hboundary : 0 < cutEdgeCount graph cut := by
    unfold cutEdgeCount
    apply lt_of_lt_of_le hinner
    exact Finset.single_le_sum (fun i' _ => Nat.zero_le
      (Finset.univ.filter (fun j ↦ j ∉ cut ∧ graph.Adj i' j)).card) hi
  have hcutCard : (0 : ℝ) < cut.card := by exact_mod_cast hcut.card_pos
  positivity

/-- Uniform edge-specific weights `2/(N h_E(G))` on graph edges. -/
noncomputable def expansionWeights {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hexpansion : 0 < edgeExpansion graph) :
    EdgeWeights Node := by
  classical
  exact
    { weight := fun i j =>
        if graph.Adj i j then
          2 / ((nodeCount Node : ℝ) * edgeExpansion graph)
        else 0
      symmetric := by
        intro i j
        rw [graph.adj_comm]
      nonnegative := by
        intro i j
        split
        · positivity
        · exact le_rfl
      diagonal := by simp }

/-- Expansion weights have exactly the communication graph as support. -/
theorem expansionWeights_supportGraph
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hexpansion : 0 < edgeExpansion graph) :
    (expansionWeights graph hexpansion).supportGraph = graph := by
  classical
  ext i j
  simp only [EdgeWeights.supportGraph, SimpleGraph.fromRel_adj,
    expansionWeights]
  constructor
  · rintro ⟨_, hpos | hpos⟩
    · by_contra hadj
      simp [hadj] at hpos
    · exact (by
        by_contra hadj
        simp [graph.adj_comm, hadj] at hpos)
  · intro hadj
    refine ⟨hadj.ne, Or.inl ?_⟩
    simp only [ite_eq_left hadj]
    have hn : (0 : ℝ) < nodeCount Node := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    positivity

private theorem cutCapacity_expansionWeights
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hexpansion : 0 < edgeExpansion graph)
    (cut : Finset Node) :
    cutCapacity (expansionWeights graph hexpansion) cut =
      (2 / ((nodeCount Node : ℝ) * edgeExpansion graph)) *
        (cutEdgeCount graph cut : ℝ) := by
  classical
  let coefficient : ℝ :=
    2 / ((nodeCount Node : ℝ) * edgeExpansion graph)
  have hinner (i : Node) :
      (∑ j ∈ (Finset.univ.filter fun j => j ∉ cut),
          if graph.Adj i j then coefficient else 0) =
        coefficient *
          ((Finset.univ.filter fun j => j ∉ cut ∧ graph.Adj i j).card : ℝ) := by
    calc
      _ = coefficient * ∑ j ∈ (Finset.univ.filter fun j => j ∉ cut),
          if graph.Adj i j then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : graph.Adj i j <;> simp [hij]
      _ = _ := by
        rw [Finset.sum_boole]
        congr 1
        norm_cast
        apply congrArg Finset.card
        ext j
        simp
  unfold cutCapacity cutEdgeCount
  simp only [expansionWeights]
  change (∑ i ∈ cut, ∑ j ∈ (Finset.univ.filter fun j => j ∉ cut),
      if graph.Adj i j then coefficient else 0) = _
  simp_rw [hinner]
  rw [Nat.cast_sum, Finset.mul_sum]

private theorem cutCapacity_compl
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    (weights : EdgeWeights Node) (cut : Finset Node) :
    cutCapacity weights cutᶜ = cutCapacity weights cut := by
  classical
  rw [← weightedTV_cutIndicator weights cutᶜ,
    ← weightedTV_cutIndicator weights cut]
  unfold weightedTV
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ cut <;> by_cases hj : j ∈ cut <;>
    simp [cutIndicator, hi, hj]

private theorem cutDemand_compl
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    (cut : Finset Node) : cutDemand cutᶜ = cutDemand cut := by
  unfold cutDemand
  rw [Finset.card_compl]
  simp only [nodeCount]
  rw [Nat.cast_sub (Finset.card_le_univ cut)]
  ring

/-- Uniform expansion weights satisfy all cut inequalities. -/
theorem expansionWeights_admissible
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hcard : 1 ≤ nodeCount Node)
    (hexpansion : 0 < edgeExpansion graph) :
    (expansionWeights graph hexpansion).Admissible := by
  classical
  intro cut hcut hproper
  have hn : (0 : ℝ) < nodeCount Node := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hcard)
  have proveSmall (candidate : Finset Node) (hcandidate : candidate.Nonempty)
      (hsmall : 2 * candidate.card ≤ nodeCount Node) :
      cutDemand candidate ≤
        cutCapacity (expansionWeights graph hexpansion) candidate := by
    have hk : (0 : ℝ) < candidate.card := by
      exact_mod_cast hcandidate.card_pos
    have hratio := edgeExpansion_le_cutRatio graph candidate hcandidate hsmall
    have hboundary :
        edgeExpansion graph * (candidate.card : ℝ) ≤
          (cutEdgeCount graph candidate : ℝ) :=
      (le_div_iff₀ hk).mp hratio
    have hkN : (candidate.card : ℝ) ≤ nodeCount Node := by
      exact_mod_cast Finset.card_le_univ candidate
    rw [cutCapacity_expansionWeights]
    unfold cutDemand
    calc
      (2 * (candidate.card : ℝ) *
          ((nodeCount Node : ℝ) - candidate.card)) /
            ((nodeCount Node : ℝ) ^ 2) ≤
          (2 * (candidate.card : ℝ) * (nodeCount Node : ℝ)) /
            ((nodeCount Node : ℝ) ^ 2) := by
              gcongr
              linarith
      _ = 2 * (candidate.card : ℝ) / (nodeCount Node : ℝ) := by
        field_simp
      _ = (2 / ((nodeCount Node : ℝ) * edgeExpansion graph)) *
          (edgeExpansion graph * (candidate.card : ℝ)) := by
        field_simp
      _ ≤ (2 / ((nodeCount Node : ℝ) * edgeExpansion graph)) *
          (cutEdgeCount graph candidate : ℝ) := by
        exact mul_le_mul_of_nonneg_left hboundary (by positivity)
  by_cases hsmall : 2 * cut.card ≤ nodeCount Node
  · exact proveSmall cut hcut hsmall
  · let complement : Finset Node := cutᶜ
    have hcompNonempty : complement.Nonempty := by
      by_contra hncomp
      rw [Finset.not_nonempty_iff_eq_empty] at hncomp
      apply hproper
      ext x
      have hxnot : x ∉ complement := by simp [hncomp]
      simpa [complement] using hxnot
    have hcompSmall : 2 * complement.card ≤ nodeCount Node := by
      simp only [complement, Finset.card_compl, nodeCount]
      simp only [nodeCount] at hsmall
      omega
    calc
      cutDemand cut = cutDemand complement := by
        symm
        exact cutDemand_compl cut
      _ ≤ cutCapacity (expansionWeights graph hexpansion) complement :=
        proveSmall complement hcompNonempty hcompSmall
      _ = cutCapacity (expansionWeights graph hexpansion) cut := by
        exact cutCapacity_compl _ cut

/-- Uniform expansion weights are feasible on the communication graph. -/
theorem expansionWeights_feasibleOn
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hcard : 1 ≤ nodeCount Node)
    (hexpansion : 0 < edgeExpansion graph) :
    (expansionWeights graph hexpansion).FeasibleOn graph := by
  constructor
  · unfold EdgeWeights.SupportedOn
    rw [expansionWeights_supportGraph]
  · exact expansionWeights_admissible graph hcard hexpansion

/-- Exact total-mass objective of uniform expansion weights. -/
theorem expansionWeights_massObjective
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hcard : 1 ≤ nodeCount Node)
    (hexpansion : 0 < edgeExpansion graph) :
    massObjective (expansionWeights graph hexpansion) =
      4 * (edgeCount graph : ℝ) /
        ((nodeCount Node : ℝ) * edgeExpansion graph) := by
  classical
  have hnonempty : Nonempty Node := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) hcard)
  let coefficient : ℝ :=
    2 / ((nodeCount Node : ℝ) * edgeExpansion graph)
  unfold massObjective totalEdgeMass
  simp only [expansionWeights]
  change 2 * ((1 / 2 : ℝ) *
      ∑ i, ∑ j, if graph.Adj i j then coefficient else 0) = _
  simp_rw [sum_adjacent_const_eq, ← Finset.mul_sum]
  rw [sum_vertexDegree_eq_twice_edgeCount]
  unfold coefficient
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast @Fintype.card_ne_zero Node inferInstance hnonempty
  have hh : edgeExpansion graph ≠ 0 := ne_of_gt hexpansion
  field_simp
  ring

/-- Exact incident load of uniform expansion weights at a node. -/
theorem expansionWeights_incidentLoad
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hexpansion : 0 < edgeExpansion graph)
    (i : Node) :
    incidentLoad (expansionWeights graph hexpansion) i =
      2 * (vertexDegree graph i : ℝ) / edgeExpansion graph := by
  classical
  let coefficient : ℝ :=
    2 / ((nodeCount Node : ℝ) * edgeExpansion graph)
  unfold incidentLoad
  simp only [expansionWeights]
  change (nodeCount Node : ℝ) *
      (∑ j, if graph.Adj i j then coefficient else 0) = _
  rw [sum_adjacent_const_eq]
  unfold coefficient
  have hn : (nodeCount Node : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hh : edgeExpansion graph ≠ 0 := ne_of_gt hexpansion
  field_simp

/-- Maximum load of uniform expansion weights is bounded by
`2 Delta/h_E`. -/
theorem expansionWeights_maxLoadObjective
    {Node : Type*} [Fintype Node] [Nonempty Node]
    (graph : SimpleGraph Node) (hexpansion : 0 < edgeExpansion graph) :
    maxLoadObjective (expansionWeights graph hexpansion) ≤
      2 * maximumDegree graph / edgeExpansion graph := by
  have hdegreeBdd :
      BddAbove (Set.range fun i ↦ (vertexDegree graph i : ℝ)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  unfold maxLoadObjective
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  change incidentLoad (expansionWeights graph hexpansion) i ≤ _
  rw [expansionWeights_incidentLoad]
  have hi : (vertexDegree graph i : ℝ) ≤ maximumDegree graph :=
    le_csSup hdegreeBdd (Set.mem_range_self i)
  gcongr

/-- The finite, quantified separation available without postulating an
underspecified expander family. -/
theorem finite_expansion_and_routing_bounds
    {Node : Type*} [Fintype Node]
    (graph : SimpleGraph Node) (hcard : 1 ≤ nodeCount Node)
    (hexpansion : 0 < edgeExpansion graph) (routes : PathSystem graph) :
    massObjective (expansionWeights graph hexpansion) =
        4 * (edgeCount graph : ℝ) /
          ((nodeCount Node : ℝ) * edgeExpansion graph) ∧
      2 * averageGraphDistance graph ≤
        massObjective routes.pathWeights := by
  constructor
  · exact expansionWeights_massObjective graph hcard hexpansion
  · have h := averageGraphDistance_le_pathMass routes
    unfold massObjective
    linarith

/-- Uniform bounded-degree expanders have bounded normalization factors,
whereas every path-induced certificate has a logarithmic average factor.

The graph-theoretic logarithmic-distance estimate is an explicit hypothesis.
That estimate and the existence of bounded-degree expander families are the
literature input cited by the paper; the theorem below formalizes all of the
certificate and asymptotic bookkeeping that follows from it.
-/
theorem boundedDegreeExpander_pathSeparation
    (size : ℕ → ℕ)
    (graph : ∀ n, SimpleGraph (Fin (size n)))
    (routes : ∀ n, PathSystem (graph n))
    (hcard : ∀ n, 1 ≤ size n)
    (degreeBound expansionLower : ℝ)
    (hdegree : ∀ n, maximumDegree (graph n) ≤ degreeBound)
    (hexpansionLower : 0 < expansionLower)
    (hexpansion : ∀ n, expansionLower ≤ edgeExpansion (graph n))
    (hlogDistance :
      (fun n => Real.log (size n : ℝ)) =O[atTop]
        (fun n => averageGraphDistance (graph n))) :
    ((fun n =>
        1 + massObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))))
        =O[atTop] (fun _ => (1 : ℝ))) ∧
      ((fun n =>
        1 + maxLoadObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))))
        =O[atTop] (fun _ => (1 : ℝ))) ∧
      ((fun n => Real.log (size n : ℝ)) =O[atTop]
        (fun n => 1 + massObjective (routes n).pathWeights)) := by
  have hnonempty (n : ℕ) : Nonempty (Fin (size n)) := by
    exact Fintype.card_pos_iff.mp
      (by simpa using lt_of_lt_of_le (by norm_num) (hcard n))
  have hmaxNonneg (n : ℕ) : 0 ≤ maximumDegree (graph n) := by
    have hbdd : BddAbove
        (Set.range fun i : Fin (size n) ↦ (vertexDegree (graph n) i : ℝ)) :=
      Set.Finite.bddAbove (Set.finite_range _)
    let i : Fin (size n) :=
      Classical.choice (hnonempty n)
    calc
      0 ≤ (vertexDegree (graph n) i : ℝ) := by positivity
      _ ≤ maximumDegree (graph n) := by
        unfold maximumDegree
        exact le_csSup hbdd (Set.mem_range_self i)
  have hdegreeBoundNonneg : 0 ≤ degreeBound :=
    (hmaxNonneg 0).trans (hdegree 0)
  let bound : ℝ := 2 * degreeBound / expansionLower
  have hmaxBound (n : ℕ) :
      maxLoadObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))) ≤ bound := by
    calc
      maxLoadObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))) ≤
          2 * maximumDegree (graph n) / edgeExpansion (graph n) :=
        @expansionWeights_maxLoadObjective _ _ (hnonempty n) _ _
      _ ≤ 2 * degreeBound / edgeExpansion (graph n) := by
        apply (div_le_div_iff_of_pos_right
          (lt_of_lt_of_le hexpansionLower (hexpansion n))).2
        nlinarith [hdegree n]
      _ ≤ 2 * degreeBound / expansionLower := by
        exact div_le_div_of_nonneg_left (by positivity)
          hexpansionLower (hexpansion n)
      _ = bound := rfl
  have hmaxObjectiveNonneg (n : ℕ) :
      0 ≤ maxLoadObjective
        (expansionWeights (graph n)
          (lt_of_lt_of_le hexpansionLower (hexpansion n))) := by
    let weights := expansionWeights (graph n)
      (lt_of_lt_of_le hexpansionLower (hexpansion n))
    have hbdd : BddAbove
        (Set.range fun i : Fin (size n) ↦ incidentLoad weights i) :=
      Set.Finite.bddAbove (Set.finite_range _)
    let i : Fin (size n) :=
      Classical.choice (hnonempty n)
    calc
      0 ≤ incidentLoad weights i := by
        unfold incidentLoad
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun j _ ↦ weights.nonnegative i j
      _ ≤ maxLoadObjective weights := by
        unfold maxLoadObjective
        exact le_csSup hbdd (Set.mem_range_self i)
  have hmassObjectiveNonneg (n : ℕ) :
      0 ≤ massObjective
        (expansionWeights (graph n)
          (lt_of_lt_of_le hexpansionLower (hexpansion n))) := by
    unfold massObjective totalEdgeMass
    apply mul_nonneg (by norm_num)
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j _ ↦
      (expansionWeights (graph n)
        (lt_of_lt_of_le hexpansionLower (hexpansion n))).nonnegative i j
  have hmaxO :
      (fun n ↦
        1 + maxLoadObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))))
        =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + bound, Filter.Eventually.of_forall ?_⟩
    intro n
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonneg (by linarith [hmaxObjectiveNonneg n])]
    linarith [hmaxBound n]
  have hmassO :
      (fun n ↦
        1 + massObjective
          (expansionWeights (graph n)
            (lt_of_lt_of_le hexpansionLower (hexpansion n))))
        =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 + bound, Filter.Eventually.of_forall ?_⟩
    intro n
    have hmassMax := @massObjective_le_maxLoadObjective _ _ (hnonempty n)
      (expansionWeights (graph n)
        (lt_of_lt_of_le hexpansionLower (hexpansion n)))
    simp only [Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonneg (by linarith [hmassObjectiveNonneg n])]
    linarith [hmaxBound n]
  refine ⟨hmassO, hmaxO, ?_⟩
  apply hlogDistance.trans
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall ?_⟩
  intro n
  have havgNonneg : 0 ≤ averageGraphDistance (graph n) := by
    unfold averageGraphDistance
    positivity
  have htotalNonneg : 0 ≤ totalEdgeMass (routes n).pathWeights := by
    unfold totalEdgeMass
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg fun j _ ↦ (routes n).pathWeights.nonnegative i j
  have havg := averageGraphDistance_le_pathMass (routes n)
  have hmassNonneg : 0 ≤ massObjective (routes n).pathWeights := by
    unfold massObjective
    positivity
  simp only [Real.norm_eq_abs, one_mul]
  rw [abs_of_nonneg havgNonneg, abs_of_nonneg (by linarith)]
  unfold massObjective
  linarith

/-- Proof-carrying input for the supplementary expander-family comparison.

The cited graph-theory results supply inhabitants of this structure.  Keeping
that literature result as data avoids declaring an axiom or pretending that
Mathlib currently contains an expander-family construction.
-/
structure BoundedDegreeExpanderFamily where
  /-- Number of vertices in the `n`th graph. -/
  size : ℕ → ℕ
  /-- The `n`th graph, transported to its canonical finite vertex type. -/
  graph : (n : ℕ) → SimpleGraph (Fin (size n))
  /-- Uniform upper bound on maximum degree. -/
  degreeBound : ℝ
  /-- Uniform positive lower bound on edge expansion. -/
  expansionLower : ℝ
  /-- Vertex counts tend to infinity. -/
  size_tendsto : Tendsto size atTop atTop
  /-- Every graph has at least two vertices. -/
  card_ge_two : (n : ℕ) → 2 ≤ size n
  /-- Every graph is connected. -/
  connected : (n : ℕ) → (graph n).Connected
  /-- The degree bound is positive. -/
  degreeBound_pos : 0 < degreeBound
  /-- Maximum degrees satisfy the uniform bound. -/
  degree_le : (n : ℕ) → maximumDegree (graph n) ≤ degreeBound
  /-- The expansion lower bound is positive. -/
  expansionLower_pos : 0 < expansionLower
  /-- Edge expansions satisfy the uniform lower bound. -/
  expansion_le : (n : ℕ) → expansionLower ≤ edgeExpansion (graph n)
  /-- Logarithmic size is bounded by average graph distance. -/
  log_le_averageDistance :
    (fun n ↦ Real.log (size n : ℝ)) =O[atTop]
      (fun n ↦ averageGraphDistance (graph n))

/-- Every supplied bounded-degree expander family has the claimed separation,
uniformly over all reversal-compatible path systems. -/
theorem BoundedDegreeExpanderFamily.pathSeparation
    (family : BoundedDegreeExpanderFamily)
    (routes : ∀ n, PathSystem (family.graph n)) :
    ((fun n ↦
        1 + massObjective
          (expansionWeights (family.graph n)
            (lt_of_lt_of_le family.expansionLower_pos
              (family.expansion_le n))))
        =O[atTop] (fun _ ↦ (1 : ℝ))) ∧
      ((fun n ↦
        1 + maxLoadObjective
          (expansionWeights (family.graph n)
            (lt_of_lt_of_le family.expansionLower_pos
              (family.expansion_le n))))
        =O[atTop] (fun _ ↦ (1 : ℝ))) ∧
      ((fun n ↦ Real.log (family.size n : ℝ)) =O[atTop]
        (fun n ↦ 1 + massObjective (routes n).pathWeights)) := by
  exact boundedDegreeExpander_pathSeparation
    family.size family.graph routes (fun n ↦ le_trans (by decide) (family.card_ge_two n))
    family.degreeBound family.expansionLower family.degree_le
    family.expansionLower_pos family.expansion_le
    family.log_le_averageDistance

end

end ComparatorAdaptiveNetworkRegret
