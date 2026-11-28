import ComparatorAdaptiveNetworkRegret.Correction
import ComparatorAdaptiveNetworkRegret.Counterexamples
import ComparatorAdaptiveNetworkRegret.Hilbert

namespace ComparatorAdaptiveNetworkRegret

example : (halfGraphWeights (⊤ : SimpleGraph (Fin 1))).Admissible := by
  exact halfGraphWeights_admissible _ SimpleGraph.connected_top (by decide)

example (β : EdgeWeights (Fin 1)) (hβ : β.Admissible) : β.supportGraph.Connected := by
  exact admissible_support_connected β (by decide) hβ

example (game : OnlineLearningGame (Fin 1)) (connected : game.graph.Connected)
    (i : Fin 1) :
    (EdgeCorrection.universalHalf game connected).scale i = game.gradientBound := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [EdgeCorrection.universalHalf, EdgeCorrection.scale, localScale,
    incidentLoad, halfGraphWeights]

example (G : ℝ) (x : Fin 1 → ℝ) :
    signCorrection G (halfGraphWeights (⊤ : SimpleGraph (Fin 1))) x 0 = 0 := by
  simp [signCorrection, halfGraphWeights]

example (game : OnlineLearningGame (Fin 1)) (connected : game.graph.Connected)
    {Time : Type*} [Fintype Time] (play : game.Play Time)
    (bound : Fin 1 → ℝ → ℝ)
    (hbase : (EdgeCorrection.universalHalf game connected).HasRegretBounds play bound)
    (u : ℝ) :
    play.regret u ≤ bound 0 (game.gradientBound * u) := by
  have h := blackBoxNodewiseTransfer (EdgeCorrection.universalHalf game connected)
    play hbase u
  simpa [average, nodeCount, EdgeCorrection.universalHalf, EdgeCorrection.scale,
    localScale, incidentLoad, halfGraphWeights] using h

example :
    1 + massObjective (canonicalPathWeights 1 (pathGraph_isTree_of_pos 1 (by decide))) = 1 := by
  have h := canonicalPath_massFactor 1 (by decide) (pathGraph_isTree_of_pos 1 (by decide))
  norm_num at h ⊢
  exact h

example :
    1 + maxLoadObjective (canonicalPathWeights 1 (pathGraph_isTree_of_pos 1 (by decide))) = 1 := by
  have h := canonicalPath_odd_maxFactor 0 (pathGraph_isTree_of_pos 1 (by decide))
  norm_num at h ⊢
  exact h

example : 1 + maxLoadObjective (canonicalStarWeights (0 : Fin 1)) = 1 := by
  have h := canonicalStar_maxFactor (0 : Fin 1)
  norm_num [nodeCount] at h ⊢
  exact h

example : 1 + massObjective (canonicalStarWeights (0 : Fin 1)) = 1 := by
  have h := canonicalStar_massFactor (0 : Fin 1)
  norm_num [nodeCount] at h ⊢
  exact h

example (ε : ℝ) : independentLowLoss ε 1 1 = -(1 / 18 : ℝ) := by
  norm_num [independentLowLoss, twoNodeKinkLowLoss, affineLoss]

end ComparatorAdaptiveNetworkRegret
