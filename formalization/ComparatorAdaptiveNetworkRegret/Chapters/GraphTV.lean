import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Graph

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Graph Total Variation and Cut Domination" =>

The paper assigns weights to undirected edges and writes corrections as sums
over neighbors. The formal API stores these coefficients symmetrically as
$`\beta_{ij}`. The factor $`1/2` in edge sums counts the two ordered
representations of an undirected edge exactly once.

:::definition "edge_weights" (lean := "ComparatorAdaptiveNetworkRegret.EdgeWeights, ComparatorAdaptiveNetworkRegret.EdgeWeights.supportGraph, ComparatorAdaptiveNetworkRegret.EdgeWeights.SupportedOn")
An edge-weight system on a finite node type $`\iota` consists of numbers
$`\beta_{ij}` satisfying
$$`
  \beta_{ij}=\beta_{ji},\qquad \beta_{ij}\ge0,
  \qquad \beta_{ii}=0.
`
Support on a communication graph is the additional assertion that
$`\beta_{ij}=0` whenever $`i` and $`j` are not adjacent.  Thus multiedges and
loops are outside the formal model, matching the simple-graph reading of the
manuscript.
:::

:::definition "weighted_graph_tv" (uses := "edge_weights,complete_disagreement") (lean := "ComparatorAdaptiveNetworkRegret.weightedTV")
The weighted total variation of $`x:\iota\to\mathbb R` is
$$`
 \operatorname{TV}_\beta(x)
 =\frac12\sum_{i,j}\beta_{ij}|x_i-x_j|.
`
For the weight $`1` on every adjacency this is the ordinary graph total
variation.  For weight $`1/2` on every adjacency it is half of ordinary total
variation, exactly the normalization in the preprocessing-free wrapper.
:::

:::definition "cut_capacity" (uses := "edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.cutCapacity, ComparatorAdaptiveNetworkRegret.cutDemand")
For a finite vertex set $`U\subseteq\iota`, define
$$`
 \beta(\delta U)=\sum_{i\in U}\sum_{j\notin U}\beta_{ij},
 \qquad
 d_N(U)=\frac{2|U|(N-|U|)}{N^2}.
`
The capacity sum crosses each undirected cut edge once.  The demand
$`d_N(U)` is the capacity of the same cut in the complete graph with edge
weight $`2/N^2`.
:::

:::definition "admissible_edge_weights" (uses := "cut_capacity") (lean := "ComparatorAdaptiveNetworkRegret.EdgeWeights.Admissible")
The weights $`\beta` are *admissible* when every nonempty proper cut satisfies
$$`
  \beta(\delta U)\ge d_N(U).
`
Nonnegativity remains part of {bpref "edge_weights"}[the bundled weight
structure]. The coarea identity is linear in the edge weights. The local
correction bound uses nonnegativity to bound the correction by the incident load.
:::

:::lemma_ "indicator_disagreement" (uses := "complete_disagreement,cut_capacity") (lean := "ComparatorAdaptiveNetworkRegret.cutIndicator, ComparatorAdaptiveNetworkRegret.completeDisagreement_cutIndicator, ComparatorAdaptiveNetworkRegret.completeDisagreement_indicator")
For the indicator profile $`\mathbf 1_U`,
$$`
  D_N(\mathbf 1_U)=d_N(U).
`
:::

:::proof "indicator_disagreement"
The checked proof first pairs orientations through
`sum_abs_sub_eq_two_sum_posPart`:
$$`
 \sum_{i,j}|\mathbf1_U(i)-\mathbf1_U(j)|
 =2\sum_{i,j}\max(\mathbf1_U(i)-\mathbf1_U(j),0).
`
The positive-part summand is one exactly for $`i\in U,j\notin U`.
`cutIndicator_posPart_sum` evaluates the inner conditional sum as the
cardinality of `Finset.univ.filter (· ∉ U)`, uses
`Finset.card_filter_add_card_filter_not` to identify that cardinality with
$`N-|U|`, and obtains $`|U|(N-|U|)`.  Unfolding `completeDisagreement` and
`cutDemand` then leaves a `ring` identity.  This proof also covers the empty
node type without a separate case split.
:::

:::lemma_ "indicator_weighted_tv" (uses := "weighted_graph_tv,cut_capacity") (lean := "ComparatorAdaptiveNetworkRegret.weightedTV_cutIndicator, ComparatorAdaptiveNetworkRegret.weightedTV_indicator")
For the same indicator profile,
$$`
  \operatorname{TV}_\beta(\mathbf 1_U)=\beta(\delta U).
`
:::

:::proof "indicator_weighted_tv" (uses := "weighted_graph_tv")
Again pair the two orientations, now with
`weighted_sum_abs_sub_eq_two_sum_posPart`; its proof uses
`Finset.sum_comm` and `EdgeWeights.symmetric` for the swapped term.  The
positive-part double sum is reduced pointwise by membership case splits to
$$`
 \sum_{i\in U}\sum_{j\notin U}\beta_{ij},
`
which is exactly `cutCapacity`.  Rewriting these two helper equalities in
`weightedTV` cancels the outer factor $`1/2` by `ring`.
:::

:::lemma_ "finite_coarea" (uses := "weighted_graph_tv,cut_capacity") (lean := "ComparatorAdaptiveNetworkRegret.superlevel, ComparatorAdaptiveNetworkRegret.integrable_cutDemand_superlevel, ComparatorAdaptiveNetworkRegret.integrable_cutCapacity_superlevel, ComparatorAdaptiveNetworkRegret.completeDisagreement_coarea, ComparatorAdaptiveNetworkRegret.weightedTV_coarea")
For the strict superlevel cut $`U_\tau=\{i:x_i>\tau\}`, the two coarea
identities are
$$`
 D_N(x)=\int_{\mathbb R}d_N(U_\tau)\,d\tau,
 \qquad
 \operatorname{TV}_\beta(x)
 =\int_{\mathbb R}\beta(\delta U_\tau)\,d\tau.
`
These are finite identities in disguise.  If
$`v_0<\cdots<v_k` are the distinct coordinate values and
$`U_r=\{i:x_i>v_r\}`, either integral is the corresponding sum over the
gaps $`v_{r+1}-v_r`.
:::

:::proof "finite_coarea" (uses := "indicator_weighted_tv")
The proof uses the oriented crossing indicator
`1_{[x_j,x_i)}`.  It is rewritten as a `Set.Ico` indicator; integrability
follows from `integrable_indicator_iff measurableSet_Ico` and
`integrableOn_const`, while `integral_indicator`, `setIntegral_const`, and
`Real.volume_Ico` give
$`\int 1_{[x_j,x_i)}=\max(x_i-x_j,0)`.
For complete disagreement, a pointwise finite-sum calculation identifies the
threshold integrand with
$$`
 \frac2{N^2}\sum_{i,j}\mathbf1_{[x_j,x_i)}(\tau).
`
The weighted-capacity integrand is similarly
$`\sum_{i,j}\beta_{ij}\mathbf1_{[x_j,x_i)}(\tau)`.
`MeasureTheory.integral_finsetSum` moves both finite sums through the integral,
and `integral_const_mul` handles each weight.  The resulting sums of positive
parts are converted back to absolute differences by the same two orientation-
pairing lemmas used for indicators.  Thus the checked implementation proves
the coarea identities directly from finite sums of interval indicators.
:::

:::lemma_ "cut_characterization" (uses := "admissible_edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.cut_characterization")
The cut constraints are necessary and sufficient:
$$`
 \beta\text{ is admissible}
 \quad\Longleftrightarrow\quad
 D_N(x)\le\operatorname{TV}_\beta(x)
 \text{ for every }x:\iota\to\mathbb R.
`
:::

:::proof "cut_characterization" (uses := "indicator_disagreement,indicator_weighted_tv,finite_coarea")
For necessity, specialize the assumed domination to $`x=\mathbf1_U` and
rewrite with {bpref "indicator_disagreement"}[] and
{bpref "indicator_weighted_tv"}[].  The empty and full cuts need no constraint.
For sufficiency, fix $`\tau` and apply admissibility to the superlevel cut
$`U_\tau`.  When this cut is empty or all of $`\iota`, both its complete
demand and weighted capacity vanish, so discharge those cases by
simplification.  This gives the pointwise inequality
$`d_N(U_\tau)\le\beta(\delta U_\tau)`.
The two integrands are integrable by
{bpref "finite_coarea"}[the explicit integrability lemmas].  Apply
`MeasureTheory.integral_mono` to the pointwise inequality and rewrite its two
integrals with the coarea identities.  This proves the exact, not merely
sufficient, characterization without introducing a second sorted-gap API.
:::

:::lemma_ "admissible_support_connected" (uses := "admissible_edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.admissible_support_connected")
If $`N\ge1` and $`\beta` is admissible, the graph formed by its positive
weights is connected.
:::

:::proof "admissible_support_connected"
Assume vertices $`u,v` are not connected in the positive support and let $`U`
be the filtered set of vertices reachable from $`u`.  Reflexivity puts $`u`
in $`U`, while the assumption keeps $`v` out, so the cut is nonempty and
proper.  If a crossing coefficient were positive, the definition of
`supportGraph` would give an adjacent support edge and extend reachability
across the cut; hence every crossing coefficient is zero.  Two nested
`Finset.sum_eq_zero` calls give zero capacity.  `Finset.card_lt_card` shows
$`0<|U|<N`, so `positivity` makes `cutDemand U` strictly positive, contradicting
the admissibility inequality.
:::

:::definition "ordinary_graph_tv" (uses := "weighted_graph_tv") (lean := "ComparatorAdaptiveNetworkRegret.graphTV, ComparatorAdaptiveNetworkRegret.halfGraphWeights, ComparatorAdaptiveNetworkRegret.weightedTV_halfGraphWeights")
For a finite simple graph $`\mathcal G`, let
$$`
 \operatorname{TV}_{\mathcal G}(x)
 =\sum_{\{i,j\}\in E(\mathcal G)}|x_i-x_j|.
`
In the symmetric-matrix API this is the half double sum with adjacency
indicator.  The weight system `halfGraphWeights` assigns $`1/2` to adjacent
pairs, so
$`\operatorname{TV}_{\beta}(x)=\tfrac12
\operatorname{TV}_{\mathcal G}(x)`.
:::

:::lemma_ "half_graph_weights_admissible" (uses := "admissible_edge_weights,ordinary_graph_tv") (lean := "ComparatorAdaptiveNetworkRegret.halfGraphWeights_admissible")
If $`\mathcal G` is connected and $`N\ge1`, the weight $`1/2` on every graph
edge is admissible.
:::

:::proof "half_graph_weights_admissible"
For a nontrivial $`U`, connectedness supplies at least one crossing edge, so
the cut capacity under half weights is at least $`1/2`.  It remains to show
$$`
 \frac{2|U|(N-|U|)}{N^2}\le\frac12.
`
After clearing the positive square $`N^2`, this is
$`4k(N-k)\le N^2`, equivalent to $`(N-2k)^2\ge0`.  The checked proof first
proves `connected_exists_adj_crossing` by induction on a walk from a vertex of
$`U` to a vertex outside it.  `Finset.single_le_sum` then lower-bounds the
capacity by the weight $`1/2` of that crossing edge.  The demand bound is
closed by `nlinarith [sq_nonneg (N - 2*k)]` after positivity of $`N` is
obtained from $`1\le N`. For a singleton there is no nontrivial cut.
:::

:::theorem "universal_half_tv" (uses := "ordinary_graph_tv") (lean := "ComparatorAdaptiveNetworkRegret.universal_half_tv")
Every connected undirected graph on at least one node satisfies
$$`
  D_N(x)\le\frac12\operatorname{TV}_{\mathcal G}(x)
  \qquad\text{for every }x.
`
:::

:::proof "universal_half_tv" (uses := "cut_characterization,half_graph_weights_admissible")
Connectedness gives $`N\ge1`. Apply {bpref "cut_characterization"}[] to
{bpref "half_graph_weights_admissible"}[the admissible half-edge weights],
then rewrite weighted total variation as half of ordinary graph total variation.
The same proof covers the singleton graph, whose disagreement and TV vanish.
:::

:::lemma_ "two_node_half_tv_equality" (lean := "ComparatorAdaptiveNetworkRegret.finTwoWitness, ComparatorAdaptiveNetworkRegret.twoNode_half_tv_equality, ComparatorAdaptiveNetworkRegret.graphTV_finTwo_top, ComparatorAdaptiveNetworkRegret.finTwo_half_tv_equality")
On the complete graph with node type $`\operatorname{Fin}2`, every profile
satisfies
$$`
 D_2(x)=\frac12\operatorname{TV}_{K_2}(x)
       =\frac12|x_0-x_1|.
`
:::

:::proof "two_node_half_tv_equality" (uses := "universal_half_tv")
Expand both sums over `Fin 2`.  The diagonal terms vanish, and the two
off-diagonal terms are equal because $`|x_1-x_0|=|x_0-x_1|`.
The Lean proof performs this enumeration directly with
`simp [graphTV, completeDisagreement, nodeCount]`, rewrites the reversed
absolute difference using `abs_sub_comm`, and closes the normalization by
`ring`.
:::

:::corollary "universal_half_sharp" (lean := "ComparatorAdaptiveNetworkRegret.universal_half_sharp")
The constant $`1/2` is sharp uniformly over all connected finite graphs.  More
precisely, if a coefficient $`q` satisfies
$`D_N(x)\le q\operatorname{TV}_{\mathcal G}(x)` for every connected finite
graph and every profile, then $`1/2\le q`.
:::

:::proof "universal_half_sharp" (uses := "two_node_half_tv_equality")
Use $`x_0=0,x_1=1`.  By
{bpref "two_node_half_tv_equality"}[], $`D_2(x)=1/2` and
$`\operatorname{TV}_{K_2}(x)=1`.  Specialize the assumed universal domination
to the connected top graph on `Fin 2` and this witness, rewrite those two
values, and conclude $`1/2\le q` by `linarith`.  This is global sharpness; it
deliberately does not claim that $`1/2` is the optimal coefficient for each
fixed graph or node count.
:::
