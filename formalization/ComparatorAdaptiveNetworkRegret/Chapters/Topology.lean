import Verso
import VersoManual
import VersoBlueprint
import ComparatorAdaptiveNetworkRegret.Topology

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Topology-Adapted Edge Weights and Graph Factors" =>

This chapter formalizes the finite graph calculations in the paper's
`sec:graph-factors`.  The vertex type is finite, graph edges are
unordered Mathlib `SimpleGraph` edges, and a certificate is the symmetric
matrix convention of the preceding chapters.  Thus every factor of two below
is explicit: ordered demands are summed over $`(a,b)`, while certificate mass
counts an undirected edge once.

The final section gives supplementary results on expansion-based
certificates. Its hypotheses make cardinality growth, bounded degree,
positive expansion, and logarithmic average distance explicit.

# Path-induced certificates

:::definition "topology_path_system" (lean := "ComparatorAdaptiveNetworkRegret.PathSystem, ComparatorAdaptiveNetworkRegret.PathSystem.UsesEdge")
For a simple graph $`G` on $`V`, a path system chooses a walk $`P_{ab}` from
every $`a` to every $`b`, proves that the walk is a path, and requires
$$`
  P_{ba}=P_{ab}^{\mathrm{rev}}.
`
The predicate $`e\in P_{ab}` is represented by membership of the unordered
edge $`s(i,j)` in the walk's finite edge collection.  The path condition is
not needed merely to cross a cut, but it ensures that edge-indicator sums
equal walk length rather than counting a repeated traversal only once.
:::

:::definition "topology_path_weights" (uses := "topology_path_system,edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.PathSystem.pathLoad, ComparatorAdaptiveNetworkRegret.PathSystem.pathWeights, ComparatorAdaptiveNetworkRegret.PathSystem.averageRouteLength")
The normalized load and its associated certificate are
$$`
 b_{ij}^{\mathcal R}
 =\frac1{N^2}\sum_{a,b\in V}\mathbf 1\{s(i,j)\in P_{ab}\},
 \qquad
 \beta^{\mathcal R}_{ij}=b_{ij}^{\mathcal R}.
`
Also set
$$`
 L(\mathcal R)=\frac1{N^2}\sum_{a,b\in V}|P_{ab}|.
`
For the bundled `EdgeWeights` fields, nonnegativity follows termwise.  A loop
cannot occur in the edge collection of a loopless simple-graph walk, so the
diagonal is zero.  Symmetry in the edge endpoints is immediate from
`Sym2.eq_swap`, because `UsesEdge` already records an unordered edge.  The
checked `pathWeights` definition proves these three fields directly: nested
`Finset.sum_nonneg` handles nonnegativity, `Walk.adj_of_mem_edges` rules out a
diagonal edge, and two `Finset.sum_congr` calls rewrite the symmetric
indicators pointwise.  Route reversal is instead used by the cut proof for
demands whose ordered endpoints cross the cut in the reverse direction.
:::

:::theorem "topology_path_system_exists" (uses := "topology_path_system") (lean := "ComparatorAdaptiveNetworkRegret.PathSystem.nonempty_of_connected")
Every connected simple graph $`G` admits a path system:
$$`
  G\text{ connected}
  \quad\Longrightarrow\quad
  \operatorname{Nonempty}(\operatorname{PathSystem}(G)).
`
The Lean statement does not require finiteness.  In the finite applications
below, it says in particular that quantification over path systems on a
connected communication graph is never vacuous.
:::

:::proof "topology_path_system_exists"
Use the strict total well-order `WellOrderingRel` to orient every unordered
pair of vertices.  If $`a\prec b`, choose a witness
$`p_{ab}:G.\mathrm{Walk}\ a\ b` and its path proof from
`SimpleGraph.Connected.exists_isPath`.  Define the selected route by the three
cases
$$`
 P_{aa}=\operatorname{nil},\qquad
 P_{ab}=p_{ab}\ (a\prec b),\qquad
 P_{ab}=p_{ba}^{\mathrm{rev}}\ (b\prec a).
`
In Lean, make the chosen oriented walk and its certificate two local
noncomputable definitions so that both projections reduce under the same
case split.  Prove `isPath` using `Walk.IsPath.nil`, the chosen certificate,
and `Walk.IsPath.reverse`.  For `reverse_route`, split with
`trichotomous_of WellOrderingRel a b`; the diagonal case simplifies, and the
two strict cases close with `Walk.reverse_reverse`.  These fields build a
`PathSystem G`, which is then wrapped in `Nonempty.intro`.
:::

:::theorem "topology_path_weights_feasible" (uses := "topology_path_weights,admissible_edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.PathSystem.pathWeights_supportedOn, ComparatorAdaptiveNetworkRegret.PathSystem.pathWeights_admissible, ComparatorAdaptiveNetworkRegret.PathSystem.pathWeights_feasibleOn, ComparatorAdaptiveNetworkRegret.EdgeWeights.FeasibleOn")
Every path-induced certificate is supported on $`G` and satisfies all cut
constraints.  Consequently
$$`
  \beta^{\mathcal R}\in\mathcal C(G).
`
Here `FeasibleOn` packages exactly `SupportedOn G` and `Admissible`.
:::

:::proof "topology_path_weights_feasible"
Support is local: if $`s(i,j)` occurs in the edge collection of a `G.Walk`,
then `G.Adj i j`.  Apply this to each nonzero summand in the definition of
$`b_{ij}^{\mathcal R}`; conversely, when `¬ G.Adj i j`, every indicator is
false and the finite sum is zero.
For admissibility fix a nonempty proper `Finset` $`U`.  First prove the
crossing lemma for a single walk:
$$`
 a\in U,\ b\notin U
 \quad\Longrightarrow\quad
 1\le \sum_{i\in U}\sum_{j\notin U}
       \mathbf 1\{s(i,j)\in P_{ab}\}.
`
The helper `walk_exists_cut_crossing` proves this by induction on the walk.
Membership starts true and ends false, so
some consecutive vertices have different membership; orient that unordered
edge from the endpoint in $`U`.  Two applications of `Finset.single_le_sum`
turn the witness into the real-valued lower bound on the crossing indicator
sum.
Sum the inequality over $`a\in U` and $`b\notin U`.  Commute the four finite
sums with `Finset.sum_comm`, enlarge the route-pair sum to all ordered pairs
using nonnegativity, and unfold the path load.  There are
$`|U|(N-|U|)` such oriented pairs.  The reverse orientation contributes the
same route loads because the weights are symmetric, so the required capacity
is at least $`2|U|(N-|U|)/N^2`.  Use `Finset.card_compl` and `Nat.cast_sub`
only after recording $`|U|\le N`; clear the positive $`N^2` denominator and
finish with `ring`.  The bundled feasibility theorem is then `And.intro` of
the support and admissibility results.
:::

:::lemma_ "topology_route_mass_identity" (uses := "topology_path_weights,edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.PathSystem.totalEdgeMass_pathWeights, ComparatorAdaptiveNetworkRegret.PathSystem.twice_totalEdgeMass_pathWeights, ComparatorAdaptiveNetworkRegret.PathSystem.massObjective_pathWeights")
Path load has the exact mass identity
$$`
 |\beta^{\mathcal R}|_E=L(\mathcal R),
 \qquad
 2|\beta^{\mathcal R}|_E
 =\frac2{N^2}\sum_{a,b}|P_{ab}|.
`
Equivalently, the mass-program objective of route weights is twice their
normalized total route length.
:::

:::proof "topology_route_mass_identity"
Expand the half double sum defining total edge mass and substitute the route
load.  Move the scalar $`N^{-2}` outside and commute the edge and route-pair
sums.  For a fixed simple route, the symmetric double sum over $`i,j` counts
every unordered route edge twice, and the outer $`1/2` cancels those two
orientations.  The checked proof establishes the helper
$$`
 \frac12\sum_{i,j}\mathbf1\{s(i,j)\in P.edges\}=P.length,
`
using `orderedPairCount_list`.  Its induction counts the two orientations of
one non-diagonal `Sym2` edge, uses `(routes.isPath a b).isTrail.edges_nodup`,
and rewrites `List.length` with `SimpleGraph.Walk.length_edges`.  Four
applications of `Finset.sum_comm` exchange the route and edge sums, after
which `simp_rw` applies the helper and `ring` handles the normalization.  No
empty/nonempty case split is required.  The two other displayed identities
follow by rewriting this theorem and unfolding `massObjective`.
:::

:::definition "topology_average_graph_distance" (lean := "ComparatorAdaptiveNetworkRegret.averageGraphDistance")
The normalized average ordered-pair graph distance is
$$`
 \overline d(G)=\frac1{N^2}\sum_{a,b\in V}\operatorname{dist}_G(a,b).
`
It is kept as a finite real sum, so the later comparison requires no
probability-space API.
:::

:::lemma_ "topology_routing_distance_lower_bound" (uses := "topology_average_graph_distance") (lean := "ComparatorAdaptiveNetworkRegret.averageGraphDistance_le_pathMass")
Every path system obeys
$$`
  \overline d(G)\le |\beta^{\mathcal R}|_E.
`
:::

:::proof "topology_routing_distance_lower_bound" (uses := "topology_route_mass_identity")
For every ordered pair, apply the Mathlib shortest-distance inequality
$`\operatorname{dist}_G(a,b)\le(P_{ab}).length` to the selected walk.  Cast
that natural-number inequality to `Real` with `exact_mod_cast`, sum twice with
`Finset.sum_le_sum`, and multiply by the nonnegative factor $`N^{-2}`.  The
proof first rewrites the right side using
{bpref "topology_route_mass_identity"}[the route mass identity], unfolds the
two averages, and applies `graph.dist_le (routes.route a b)` pointwise.
:::

# Feasible programs and trees

:::definition "topology_certificate_objectives" (uses := "edge_mass_and_load,topology_path_weights_feasible") (lean := "ComparatorAdaptiveNetworkRegret.maxLoadObjective, ComparatorAdaptiveNetworkRegret.massObjective, ComparatorAdaptiveNetworkRegret.EdgeWeights.MinimizesMaxLoadOn, ComparatorAdaptiveNetworkRegret.EdgeWeights.MinimizesMassOn")
The two finite programs use
$$`
 K_\infty(\beta)=\max_i\kappa_i,
 \qquad K_1(\beta)=2|\beta|_E.
`
`maxLoadObjective` is written as the supremum of the finite range of
`incidentLoad`; on a nonempty vertex type this is its maximum.  The predicates
`MinimizesMaxLoadOn` and `MinimizesMassOn` pair feasibility with comparison
against every feasible certificate on the same graph.
The proofs establish and repeatedly use the finite-range rules
`f i ≤ sSup (Set.range f)` and
`sSup (Set.range f) ≤ c ↔ ∀ i, f i ≤ c`, under `[Nonempty V]`.
They turn all objective comparisons into coordinatewise finite-sum
inequalities and avoid repeated conditionally-complete-lattice side goals.
:::

:::theorem "topology_average_vs_maximum_scale" (uses := "topology_certificate_objectives,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.maximumLocalScale, ComparatorAdaptiveNetworkRegret.massObjective_eq_average_incidentLoad, ComparatorAdaptiveNetworkRegret.massObjective_le_maxLoadObjective, ComparatorAdaptiveNetworkRegret.massObjective_lt_maxLoadObjective_of_nonconstant, ComparatorAdaptiveNetworkRegret.averageLocalScale_le_maximumLocalScale, ComparatorAdaptiveNetworkRegret.averageLocalScale_lt_maximumLocalScale_of_nonconstant")
On every nonempty finite network,
$$`
 K_1(\beta)=\frac1N\sum_i\kappa_i
 \le\max_i\kappa_i=K_\infty(\beta).
`
The inequality is strict whenever the incident loads are nonconstant.
Consequently, for $`G>0`,
$$`
 \bar\lambda_\beta
 =\frac1N\sum_i G(1+\kappa_i)
 \le \max_iG(1+\kappa_i)=\lambda_{\max},
`
again strictly for nonuniform loads.  This is the general average-versus-max
claim used by the proportional-endowment discussion in the paper.
:::

:::proof "topology_average_vs_maximum_scale"
First expand `incidentLoad`, `massObjective`, `totalEdgeMass`, and `average`.
Commute the finite double sum and cancel the nonzero cast of $`N` using
`Fintype.card_pos`; this proves that mass is the average incident load.
For the weak inequality, use `Finset.sum_le_sum` with the fact that every
range value is at most its finite `sSup`; identify that supremum with
`maxLoadObjective`.  For strictness, choose indices with distinct loads.
One of them lies strictly below the finite maximum; sum a pointwise weak bound
with that one strict term via `Finset.sum_lt_sum`.  The scale statements are
the same finite-average argument applied directly to `localScale`.  Under
$`G>0`, distinct incident loads give distinct local scales by cancellation,
so the strict case applies.  This avoids needing an `argmax` choice in the
statement.
:::

:::definition "topology_tree_edge_component" (lean := "ComparatorAdaptiveNetworkRegret.treeEdgeComponent")
For an adjacent pair $`i\sim j` in a tree, let $`S_{i\mid j}` be the vertices
reachable from $`i` after deleting the unordered edge $`s(i,j)`.  This is the
component on the $`i` side of the deleted edge, represented as a filtered
`Finset.univ`.
:::

:::theorem "topology_tree_edge_lower_bound" (uses := "topology_tree_edge_component,cut_capacity") (lean := "ComparatorAdaptiveNetworkRegret.tree_edge_weight_lower_bound")
If $`s=|S_{i\mid j}|` and $`\beta\in\mathcal C(G)`, then
$$`
  \beta_{ij}\ge \frac{2s(N-s)}{N^2}.
`
Thus each tree edge has its own unavoidable lower bound, not merely a bound on
the total objective.
:::

:::proof "topology_tree_edge_lower_bound" (uses := "topology_path_weights_feasible")
From `graph.IsTree` and `graph.Adj i j`, the proof first shows
$`i\in S_{i\mid j}` by reflexivity.  It obtains $`j\notin S_{i\mid j}` from
`SimpleGraph.isAcyclic_iff_forall_adj_isBridge` and
`SimpleGraph.isBridge_iff`.  If an adjacent pair $`a,b` crosses the component,
then any edge other than $`s(i,j)` would survive `deleteEdges` and extend the
reachability of $`a` to $`b`; this proves the unique-crossing-edge lemma.
Apply feasibility's admissibility field to $`S_{i\mid j}`.  It is nonempty
and proper by the endpoint facts.  Support on $`G` kills every nonedge in the
cut-capacity sum, and the unique-crossing-edge lemma reduces the remaining
finite sum to $`\beta_{ij}`.  Rewrite `cutDemand`, `Finset.card_compl`, and
the real cast of subtraction to obtain the displayed expression.  In the
finite-sum reduction, positivity of a crossing coefficient creates an edge in
`supportGraph`, `SupportedOn` maps it into $`G`, and two nested
`Finset.sum_eq_single` calls leave only $`\beta_{ij}`.
:::

:::definition "topology_tree_path_system" (uses := "topology_path_system") (lean := "ComparatorAdaptiveNetworkRegret.treePathSystem")
For a tree, `treePathSystem` chooses Mathlib's unique simple path between each
ordered pair.  Uniqueness proves that the path chosen for $`(b,a)` is the
reverse of the one chosen for $`(a,b)`.
To fill the definition, use `IsTree.existsUnique_path`, retain both the
`IsPath` proof and uniqueness clause from `Classical.choose_spec`, and apply
uniqueness to the reversed chosen path.  Normalize any dependent endpoints
with `Walk.reverse_reverse` before the final equality.
:::

:::theorem "topology_tree_componentwise_minimal" (uses := "topology_tree_path_system,topology_path_weights") (lean := "ComparatorAdaptiveNetworkRegret.treePathSystem_usesEdge_iff_opposite_components, ComparatorAdaptiveNetworkRegret.treePathSystem_pathLoad_eq_cutDemand, ComparatorAdaptiveNetworkRegret.tree_pathWeights_componentwise_minimal, ComparatorAdaptiveNetworkRegret.tree_pathWeights_supportGraph")
Unique-path weights are componentwise minimal among feasible tree
certificates, and their positive support is exactly the tree:
$$`
  b^{\mathrm{tree}}_{ij}\le\beta_{ij}\quad\text{for all }i,j,
  \qquad
  \operatorname{supp}(b^{\mathrm{tree}})=G.
`
:::

:::proof "topology_tree_componentwise_minimal" (uses := "topology_tree_edge_lower_bound")
If $`i=j` or $`i` and $`j` are not adjacent, the route load is zero by the
diagonal and support lemmas, and the target follows from nonnegativity of
$`\beta`.  For an edge, delete it and write $`S=S_{i\mid j}`.  The unique
path between $`a` and $`b` uses the edge precisely when the endpoints lie on
opposite sides of $`S`.  Hence exactly
$`2|S|(N-|S|)` ordered pairs contribute and
$$`
 b^{\mathrm{tree}}_{ij}=\frac{2|S|(N-|S|)}{N^2}.
`
Combine this equality with {bpref "topology_tree_edge_lower_bound"}[the cut
lower bound].  The checked endpoint-separation equivalence first relates edge
use to non-reachability after deletion: one direction converts a surviving
walk to `Walk.toPath` and invokes uniqueness of the tree path, while the other
uses `Walk.mem_edges_of_not_reachable_deleteEdges`.  A bridge argument then
identifies non-reachability with lying on opposite sides.  Rewriting the
indicator sum as the disagreement of `cutIndicator` gives the cut demand
directly via `completeDisagreement_cutIndicator`.
For support equality, use `SimpleGraph.ext`.  One implication is route-weight
support.  In the other direction, an adjacent edge is itself the unique
one-edge path between its endpoints, so the corresponding ordered pair makes
the load sum strictly positive.  Clear $`N^2` using the two distinct edge
endpoints to infer $`0<N`.
:::

:::theorem "topology_tree_objective_minimality" (uses := "topology_certificate_objectives") (lean := "ComparatorAdaptiveNetworkRegret.tree_pathWeights_minimize_maxLoad, ComparatorAdaptiveNetworkRegret.tree_pathWeights_minimize_mass")
Unique-path tree weights minimize both $`K_\infty` and $`K_1` over
$`\mathcal C(G)`.
:::

:::proof "topology_tree_objective_minimality" (uses := "topology_tree_componentwise_minimal,topology_path_weights_feasible,topology_certificate_objectives")
Feasibility is {bpref "topology_path_weights_feasible"}[route feasibility].
For $`K_1`, apply componentwise minimality to the symmetric double sum and use
`Finset.sum_le_sum` twice; multiplication by the nonnegative factor from the
half-sum and by two preserves the inequality.
For $`K_\infty`, first sum the componentwise inequalities over $`j` to get
$`\kappa_i(b^{\mathrm{tree}})\le\kappa_i(\beta)` for each $`i`.  The checked
proof applies `csSup_le` to the source finite range, then composes this
coordinatewise inequality with `le_csSup` for the competitor's finite range.
:::

:::definition "topology_tree_branches" (lean := "ComparatorAdaptiveNetworkRegret.treeBranchVertices, ComparatorAdaptiveNetworkRegret.treeBranchSquareSum")
After deleting every edge incident to a root $`r`, the component containing a
neighbor $`v` is its branch $`A_{r,v}`.  The formal square sum is
$$`
  Q_r=\sum_{v\sim r}|A_{r,v}|^2.
`
The neighbor index is an explicit filtered `Finset.univ`, which is convenient
for later cardinality and sum rewrites.
:::

:::theorem "topology_tree_branch_formula" (uses := "topology_tree_branches,topology_tree_path_system,edge_mass_and_load") (lean := "ComparatorAdaptiveNetworkRegret.sum_card_treeBranchVertices, ComparatorAdaptiveNetworkRegret.tree_incidentLoad_eq_branch_formula")
The exact node load of the unique-path certificate is
$$`
  \kappa_r=2(N-1)-\frac2NQ_r.
`
:::

:::proof "topology_tree_branch_formula"
First prove that the neighbor branches are pairwise disjoint and that their
union is `Finset.univ.erase r`.  Every non-root vertex has a unique path from
$`r`; its first edge selects existence of a branch, and uniqueness of that
first edge proves disjointness.  Therefore, writing
$`a_v=|A_{r,v}|`,
$$`
  \sum_{v\sim r}a_v=N-1.
`
For the edge $`s(r,v)`, the component opposite $`r` is exactly
$`A_{r,v}`.  The ordered-pair count from the previous proof gives its
unique-path weight as $`2a_v(N-a_v)/N^2`.  Substitute this into
$`\kappa_r=N\sum_v\beta_{rv}` and simplify:
$$`
 \frac2N\sum_v a_v(N-a_v)
 =2\sum_v a_v-\frac2N\sum_v a_v^2.
`
The branch-cardinality theorem is proved by commuting the neighbor and vertex
sums.  For each non-root vertex, `tree_exists_branch_neighbor` supplies a
branch and `tree_branch_neighbor_unique` shows that exactly one indicator is
one; for the root every indicator is zero because deleting its incidence
edges prevents reachability back to it.  `Finset.sum_boole` and
`Finset.card_erase_of_mem` then give $`N-1`.  The load proof rewrites each
neighbor weight as its branch cut demand, expands the sum with
`Finset.sum_sub_distrib` and `Finset.mul_sum`, substitutes the cardinality
identity, and finishes with `field_simp` using the nonzero node count supplied
by tree connectedness.
:::

# Canonical complete, path, star, and universal factors

:::definition "topology_optimal_complete_weights" (uses := "edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.optimalCompleteWeights")
The optimal weights on the complete graph are
$$`
 \beta_{ij}=\begin{cases}2/N^2,&i\ne j,\\0,&i=j.\end{cases}
`
Symmetry is `by_cases i = j`; nonnegativity uses the nonnegative square
$`N^2`; and the diagonal simplifies immediately.
:::

:::theorem "topology_optimal_complete_feasibility" (uses := "topology_optimal_complete_weights,admissible_edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.optimalCompleteWeights_supportGraph, ComparatorAdaptiveNetworkRegret.cutCapacity_optimalCompleteWeights, ComparatorAdaptiveNetworkRegret.optimalCompleteWeights_admissible")
The optimal weights on the complete graph have full off-diagonal support and meet every cut
constraint with equality.
:::

:::proof "topology_optimal_complete_feasibility"
For support, extensionality reduces adjacency in the support graph to
$`i\ne j`; this is exactly adjacency in the top simple graph.  For a cut
$`U`, every $`U\times U^c` pair has weight $`2/N^2`, so
$$`
 \beta(\delta U)=|U|(N-|U|)\frac2{N^2}=d_N(U).
`
Evaluate each constant inner sum with `Finset.sum_const`, rewrite the
complement cardinality, and cast the cardinal product.  The empty and full
cuts simplify too, although admissibility only asks for nontrivial cuts.
:::

:::theorem "topology_optimal_complete_optimality" (uses := "topology_certificate_objectives") (lean := "ComparatorAdaptiveNetworkRegret.optimalCompleteWeights_minimize_maxLoad, ComparatorAdaptiveNetworkRegret.optimalCompleteWeights_minimize_mass")
For a nonempty vertex type, the optimal weights on the complete graph
minimize both graph programs.
:::

:::proof "topology_optimal_complete_optimality" (uses := "topology_optimal_complete_feasibility")
The helper `cutCapacity_singleton` rewrites a singleton capacity as the full
row sum: `Finset.filter_ne'` removes the selected vertex and
`Finset.sum_erase` restores it using $`\beta_{ii}=0`.  From admissibility it
derives, for every node,
$`2-2/N\le\kappa_i`; when $`N=1` this follows directly from nonnegativity,
and otherwise it is the singleton-cut inequality after clearing $`N^2`.
For the maximum program, choose any vertex, apply this row lower bound, and
then `le_csSup` embeds its load into the competitor maximum.  For mass, rewrite
the objective as the average incident load, sum the same pointwise lower bound
with `Finset.sum_le_sum`, and cancel the positive node count.  The optimal
weights on the complete graph have constant load and give equality in both cases.
:::

:::theorem "topology_optimal_complete_factors" (uses := "topology_optimal_complete_weights,topology_certificate_objectives,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.incidentLoad_optimalCompleteWeights, ComparatorAdaptiveNetworkRegret.optimalComplete_factors, ComparatorAdaptiveNetworkRegret.localScale_optimalCompleteWeights, ComparatorAdaptiveNetworkRegret.averageLocalScale_optimalCompleteWeights")
Every node has incident load $`2-2/N`.  Therefore both dimensionless factors
are $`3-2/N`, and for gradient bound $`G`,
$$`
 \lambda_i=\bar\lambda=G(3-2/N).
`
:::

:::proof "topology_optimal_complete_factors"
Fix $`i`.  The row contains $`N-1` copies of $`2/N^2`, so multiplying its
sum by $`N` gives $`2(N-1)/N=2-2/N`.  The maximum of a constant finite range
is that constant.  The mass calculation counts $`N(N-1)` ordered nonloop
pairs and divides by two, then applies the factor two in `massObjective`.
Unfold `localScale` and use the incident-load formula.  For the average scale,
the checked proof sums the constant nodewise formula with `Finset.sum_const`
and cancels the nonzero node count by `field_simp`.  The same constant-load
rewrite makes the finite `sSup` simplify directly in the maximum-factor proof.
:::

:::definition "topology_canonical_path" (uses := "topology_tree_path_system") (lean := "ComparatorAdaptiveNetworkRegret.pathGraph_isTree_of_pos, ComparatorAdaptiveNetworkRegret.canonicalPathWeights")
For $`n>0`, Mathlib's `SimpleGraph.pathGraph n` is a tree.  Its canonical
certificate is the unique-path route weight.  The checked tree proof uses
`SimpleGraph.isTree_iff_connected_and_card`.  Connectedness follows by
rewriting $`n=(n-1)+1` and applying `SimpleGraph.pathGraph_connected`.  For
the edge count, it defines an injective map from `Fin (n-1)` to successor
edges, proves by `SimpleGraph.pathGraph_adj` that its image is exactly
`edgeFinset`, and then applies `Finset.card_image_of_injective`.  Thus no
separate walk-acyclicity induction is needed.
:::

:::theorem "topology_canonical_path_factors" (uses := "topology_canonical_path,topology_certificate_objectives") (lean := "ComparatorAdaptiveNetworkRegret.canonicalPath_massFactor, ComparatorAdaptiveNetworkRegret.canonicalPath_even_maxFactor, ComparatorAdaptiveNetworkRegret.canonicalPath_odd_maxFactor")
For the canonical path certificate on $`n\ge1` vertices,
$$`
 1+K_1=1+\frac{2(n^2-1)}{3n}.
`
If $`n=2k`, then $`1+K_\infty=n+1-2/n`; if $`n=2k+1`, then
$`1+K_\infty=n+1-1/n`.
:::

:::proof "topology_canonical_path_factors" (uses := "topology_tree_branch_formula,topology_route_mass_identity")
The checked proof first identifies the two path branches at a root $`r` as
`Finset.Iio r` and `Finset.Ioi r`, using reachability in the graph with the
root's incident edges deleted.  Hence
$`Q_r=r^2+(n-1-r)^2`, and the branch formula gives an explicit incident load.
For mass, rewrite `massObjective` as the average incident load.  The helper
`sum_fin_val_sq` proves
$`\sum_{r<n}r^2=n(n-1)(2n-1)/6` by induction on the range sum;
`Fin.revPerm` shows that the reflected square sum is equal.  Substitution and
`field_simp` yield the displayed average factor.
For the maximum, {bpref "topology_tree_branch_formula"}[the branch formula]
shows that the load is largest when the sum of squared branch sizes is
smallest.  At a path endpoint there is one branch of size $`n-1`; at an
interior position $`r` the sizes are $`r` and $`n-1-r`.  Complete the square
to show the minimum occurs at either central vertex.  For $`n=2k` the branch
sizes are $`k-1,k`; for $`n=2k+1` they are $`k,k`.  Substitute and use
`nlinarith` after coercing the `Fin` bounds.  To identify the supremum with
the central value, prove all nodes are bounded above and supply the central
node as a member of the range; avoid relying on an unproved `sSup = max`
simplification.
:::

:::definition "topology_canonical_star" (uses := "topology_tree_path_system") (lean := "ComparatorAdaptiveNetworkRegret.canonicalStarWeights")
The canonical star certificate is the unique-path certificate on
`SimpleGraph.starGraph center`; Mathlib supplies
`SimpleGraph.isTree_starGraph center`.
:::

:::theorem "topology_canonical_star_factors" (uses := "topology_canonical_star,topology_certificate_objectives") (lean := "ComparatorAdaptiveNetworkRegret.canonicalStar_maxFactor, ComparatorAdaptiveNetworkRegret.canonicalStar_massFactor")
For an $`N`-vertex star, including the singleton graph,
$$`
 1+K_\infty=1+\frac{2(N-1)^2}{N},
 \qquad
 1+K_1=1+\frac{4(N-1)^2}{N^2}.
`
:::

:::proof "topology_canonical_star_factors" (uses := "topology_tree_branch_formula")
Deleting the center leaves $`N-1` singleton branches.  Substitute
$`Q_{\mathrm{center}}=N-1` into the branch formula to get
$`\kappa_{\mathrm{center}}=2(N-1)^2/N`.  A leaf has one branch of size
$`N-1`, giving load $`2(N-1)/N`; compare the two using $`N\ge2` to show the
center realizes the maximum.  In the singleton case there are no leaves
and both objectives vanish.
For the center, the proof shows deletion of all incident edges is `⊥`, so
each branch is a singleton; `Finset.filter_ne` and
`Finset.card_erase_of_mem` evaluate the square sum.  For a leaf, the only
neighbor is the center, and the center branch is `Finset.univ.erase root`.
These two branch calculations feed the general load formula.  `csSup_le` and
`le_csSup` identify the center load as the maximum.  For mass, the proof
rewrites the finite sum of incident loads as the center term plus the constant
leaf term using `Finset.sum_erase_add`, then invokes
`massObjective_eq_average_incidentLoad` and simplifies by `field_simp` and
`ring`.
:::

:::definition "topology_graph_size_statistics" (lean := "ComparatorAdaptiveNetworkRegret.vertexDegree, ComparatorAdaptiveNetworkRegret.maximumDegree, ComparatorAdaptiveNetworkRegret.edgeCount")
The graph statistics appearing in the factor table are the neighbor-set
cardinality $`d_i`, its finite maximum $`\Delta`, and the number of unordered
edges $`|E|`.  `ncard` is used so the definitions do not require a decidable
adjacency instance in their signatures; finiteness comes from the ambient
finite vertex type when the values are evaluated.
:::

:::theorem "topology_active_edge_counts" (uses := "topology_canonical_path,topology_canonical_star,topology_graph_size_statistics") (lean := "ComparatorAdaptiveNetworkRegret.canonicalPath_activeEdgeCount, ComparatorAdaptiveNetworkRegret.canonicalStar_activeEdgeCount, ComparatorAdaptiveNetworkRegret.optimalComplete_activeEdgeCount")
The active supports in the canonical constructions have sizes
$$`
 |E_{\mathrm{path}}|=n-1,
 \qquad |E_{\mathrm{star}}|=N-1,
 \qquad |E_{\mathrm{complete}}|=\binom N2.
`
:::

:::proof "topology_active_edge_counts" (uses := "topology_tree_componentwise_minimal,topology_optimal_complete_feasibility")
The path and star support graphs equal their underlying trees by
{bpref "topology_tree_componentwise_minimal"}[the support theorem].  For each
tree, `SimpleGraph.IsTree.card_edgeFinset` gives
`edgeFinset.card + 1 = Fintype.card`; rewriting `edgeCount` via
`Set.ncard_eq_toFinset_card` and using the relevant nonempty cardinality then
lets `omega` derive $`N-1`.  For the complete graph, support equality reduces
the goal to `SimpleGraph.ncard_edgeSet_top`, which is exactly
`Nat.choose N 2`.
:::

:::theorem "topology_universal_half_factors" (uses := "ordinary_graph_tv,topology_graph_size_statistics,topology_certificate_objectives,local_scale") (lean := "ComparatorAdaptiveNetworkRegret.halfGraphWeights_supportGraph, ComparatorAdaptiveNetworkRegret.incidentLoad_halfGraphWeights, ComparatorAdaptiveNetworkRegret.halfGraphWeights_maxFactor, ComparatorAdaptiveNetworkRegret.halfGraphWeights_massFactor, ComparatorAdaptiveNetworkRegret.localScale_halfGraphWeights, ComparatorAdaptiveNetworkRegret.averageLocalScale_halfGraphWeights")
Universal half-edge weights activate exactly the communication edges and obey
$$`
 \kappa_i=\frac N2d_i,
 \quad 1+K_\infty=1+\frac N2\Delta,
 \quad 1+K_1=1+|E|,
`
and consequently
$$`
 \lambda_i=G\left(1+\frac N2d_i\right),
 \qquad \bar\lambda=G(1+|E|).
`
:::

:::proof "topology_universal_half_factors"
Support follows because an adjacent pair has positive weight $`1/2` and a
nonedge has weight zero.  A node row has exactly $`d_i` adjacent entries of
weight $`1/2`; the proof rewrites the Boolean sum with `Finset.sum_boole` and
identifies the resulting filter with `neighborSet.toFinite.toFinset`, so
`incidentLoad` gives $`Nd_i/2`.  For the maximum, finiteness supplies an index
attaining the degree `sSup`; `csSup_le` and `le_csSup` then transport the
nodewise formula to $`N\Delta/2`.
For mass, the checked proof identifies `vertexDegree` with Mathlib's
`graph.degree` and `edgeCount` with `graph.edgeFinset.card`, then applies
`graph.sum_degrees_eq_twice_card_edges`.  It handles an empty vertex type by
showing the graph is `⊥`; in the nonempty case it rewrites mass as average
incident load and cancels $`N`.  The local scale is a direct incident-load
rewrite, and the average scale reuses `averageLocalScale_eq_totalEdgeMass`
together with the mass factor.
:::

# Supplementary expansion certificates and the finite comparison

This section compares expansion-based certificates with path-induced weights.

:::definition "topology_edge_expansion" (uses := "topology_graph_size_statistics") (lean := "ComparatorAdaptiveNetworkRegret.cutEdgeCount, ComparatorAdaptiveNetworkRegret.edgeExpansion")
For a finite cut $`U`, `cutEdgeCount` counts graph edges once from their
endpoint in $`U`.  The edge expansion is
$$`
 h_E(G)=\min_{\varnothing\ne U,\;2|U|\le N}
          \frac{|\delta(U)|}{|U|}.
`
The Lean definition uses `sInf` of the displayed finite set of real ratios.
The later hypotheses ensure this set is nonempty and bounded, so it behaves
as a finite minimum.
:::

:::lemma_ "topology_edge_expansion_rules" (uses := "topology_edge_expansion") (lean := "ComparatorAdaptiveNetworkRegret.edgeExpansion_le_cutRatio, ComparatorAdaptiveNetworkRegret.edgeExpansion_pos")
Every eligible cut satisfies
$$`
 h_E(G)\le\frac{|\delta(U)|}{|U|}.
`
If $`G` is connected and $`N\ge2`, then $`h_E(G)>0`.
:::

:::proof "topology_edge_expansion_rules"
For the elimination inequality, put the cut's ratio into the defining set and
apply `sInf_le`.  Show the set is bounded below by zero because both
cardinalities are nonnegative and the denominator is positive for a nonempty
cut.
For positivity, enumerate all eligible `Finset` cuts.  The set is nonempty:
a singleton exists because $`N\ge2` and satisfies $`2\le N`.  Connectivity
implies each eligible proper cut has a crossing edge, hence
$`1\le|\delta(U)|`; nonemptiness gives $`1\le|U|`, so every ratio is strictly
positive.  The checked proof shows the ratio set is a subset of the finite
range indexed by `Finset Node`, then applies `Set.Finite.lt_csInf_iff` to reduce
strict positivity of the infimum to strict positivity of every member.  A
walk-crossing induction and `Finset.single_le_sum` prove that each boundary
count is positive.  This finite-set argument avoids the false general
inference that an arbitrary infimum of positive reals is positive.
:::

:::definition "topology_expansion_weights" (uses := "topology_edge_expansion,edge_weights") (lean := "ComparatorAdaptiveNetworkRegret.expansionWeights")
Given $`h_E(G)>0`, assign the uniform graph-edge weight
$$`
 \beta^{\mathrm{exp}}_{ij}
 =\begin{cases}
   2/(Nh_E(G)),&i\sim j,\\0,&\text{otherwise}.
  \end{cases}
`
Positivity of expansion and $`N>0` supply the nonzero, positive denominator
for the bundled nonnegativity and support arguments.
:::

:::theorem "topology_expansion_feasibility" (uses := "topology_expansion_weights") (lean := "ComparatorAdaptiveNetworkRegret.expansionWeights_supportGraph, ComparatorAdaptiveNetworkRegret.expansionWeights_admissible, ComparatorAdaptiveNetworkRegret.expansionWeights_feasibleOn")
For $`N\ge1` and positive expansion, these weights have support exactly
$`G` and belong to
$`\mathcal C(G)`.
:::

:::proof "topology_expansion_feasibility" (uses := "topology_edge_expansion_rules,topology_path_weights_feasible")
Support is pointwise: the common edge weight is strictly positive, so its
positive-support predicate is equivalent to adjacency.
For an admissibility cut $`U`, choose the smaller of $`U` and its complement.
Capacities and boundary edge counts are invariant under complement; prove
both identities by swapping endpoints in the finite double sums.  Write the
smaller cardinality as $`k`, so $`1\le k` and $`2k\le N`.  The expansion
elimination rule gives $`|\delta(U)|\ge h_E k`.  Therefore
$$`
 \beta^{\mathrm{exp}}(\delta U)
 =\frac{2|\delta(U)|}{Nh_E}
 \ge\frac{2k}{N}
 \ge\frac{2k(N-k)}{N^2}=d_N(U),
`
where the final inequality is $`N-k\le N`.  The helper
`cutCapacity_expansionWeights` establishes equality of capacity with boundary
count times the constant by rewriting adjacency indicators with
`Finset.sum_boole`.  For a small cut, `le_div_iff₀` turns the expansion-ratio
inequality into $`h_Ek\le|\delta(U)|`; positivity of $`Nh_E` permits the final
multiplication, and `field_simp` handles the exact rational identities.  If
the original cut is large, `cutDemand_compl` and `cutCapacity_compl` transfer
the proved inequality from its complement.  Pair support and admissibility to
prove feasibility.
:::

:::theorem "topology_expansion_objectives" (uses := "topology_expansion_weights,topology_graph_size_statistics,topology_certificate_objectives") (lean := "ComparatorAdaptiveNetworkRegret.expansionWeights_massObjective, ComparatorAdaptiveNetworkRegret.expansionWeights_incidentLoad, ComparatorAdaptiveNetworkRegret.expansionWeights_maxLoadObjective")
Expansion weights satisfy the exact identities
$$`
 K_1(\beta^{\mathrm{exp}})
 =\frac{4|E|}{Nh_E(G)},
 \qquad
 \kappa_i(\beta^{\mathrm{exp}})=\frac{2d_i}{h_E(G)},
`
and hence
$$`
 K_\infty(\beta^{\mathrm{exp}})
 \le\frac{2\Delta}{h_E(G)}.
`
:::

:::proof "topology_expansion_objectives"
For mass, sum the common weight over ordered adjacent pairs.  The handshake
count is $`2|E|`; the half in `totalEdgeMass` leaves $`|E|`, and the two in
`massObjective` gives $`4|E|/(Nh_E)`.  For a fixed row there are exactly
$`d_i` adjacent vertices, so
$`N\cdot d_i\cdot2/(Nh_E)=2d_i/h_E`; cancel $`N` using $`N\ge1` in the mass
theorem and using positivity implied by `h_E>0` in the incident-load theorem.
Finally, every degree is at most the finite supremum `maximumDegree`.  Multiply
by the positive factor $`2/h_E`, apply the finite-range supremum
characterization to the incident-load formula, and obtain the displayed
maximum bound.  Keeping degree and edge-count identities in `Nat` until the
last step minimizes coercion goals.
:::

:::theorem "topology_finite_routing_expansion_comparison" (lean := "ComparatorAdaptiveNetworkRegret.finite_expansion_and_routing_bounds")
For every fixed finite graph with $`N\ge1` and $`h_E(G)>0`, and every path
system $`\mathcal R`, the two constructions obey
$$`
 K_1(\beta^{\mathrm{exp}})=\frac{4|E|}{Nh_E(G)},
 \qquad
 K_1(\beta^{\mathcal R})\ge2\overline d(G).
`
:::

:::proof "topology_finite_routing_expansion_comparison" (uses := "topology_expansion_objectives,topology_routing_distance_lower_bound")
The first conjunct is {bpref "topology_expansion_objectives"}[the exact
expansion mass formula].  Multiply
{bpref "topology_routing_distance_lower_bound"}[the distance lower bound] by
two, unfold `massObjective`, and reassociate multiplication to obtain the
second conjunct.  No asymptotic notation, graph sequence, or external
expander theorem is required.
:::

:::definition "topology_bounded_degree_expander_input" (uses := "topology_average_graph_distance,topology_graph_size_statistics,topology_edge_expansion") (lean := "ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.size_tendsto, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.card_ge_two, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.connected, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.degree_le, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.expansion_le, ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.log_le_averageDistance")
A `BoundedDegreeExpanderFamily` packages vertex counts $`N_n`, graphs $`G_n`
on $`\operatorname{Fin}N_n`, and constants $`\Delta_0,h_0>0`, together with
kernel-checked witnesses of
$$`
 \begin{aligned}
 N_n&\to\infty, & N_n&\ge2, & G_n&\text{ connected},\\
 \Delta(G_n)&\le\Delta_0, & h_E(G_n)&\ge h_0.
 \end{aligned}
`
and the graph-theoretic estimate
$$`
 \log N_n=O(\overline d(G_n)).
`
The formalization takes these hypotheses as proof-carrying data.
The projection names in Lean are `size_tendsto`, `card_ge_two`, `connected`,
`degreeBound_pos`, `degree_le`, `expansionLower_pos`, `expansion_le`, and
`log_le_averageDistance`.  Path systems are deliberately not a structure
field: `BoundedDegreeExpanderFamily.pathSeparation` quantifies over every
reversal-compatible choice of routes.
:::

:::theorem "topology_bounded_degree_expander_separation" (uses := "topology_path_system,topology_certificate_objectives,topology_expansion_weights,topology_bounded_degree_expander_input") (lean := "ComparatorAdaptiveNetworkRegret.BoundedDegreeExpanderFamily.pathSeparation, ComparatorAdaptiveNetworkRegret.boundedDegreeExpander_pathSeparation")
For every supplied bounded-degree expander family and every family of path
systems $`\mathcal R_n`,
$$`
 1+K_1(\beta_n^{\mathrm{exp}})=O(1),\qquad
 1+K_\infty(\beta_n^{\mathrm{exp}})=O(1),
`
while
$$`
 \log N_n=O\bigl(1+K_1(\beta_n^{\mathcal R})\bigr).
`
Thus the expansion certificate has $`O(1)` average and maximum factors, but
every path-induced certificate pays $`\Omega(\log N_n)` in the average
factor.
:::

:::proof "topology_bounded_degree_expander_separation" (uses := "topology_expansion_objectives,topology_finite_routing_expansion_comparison")
For each $`n`, positivity of $`h_0` and $`h_0\le h_E(G_n)` supplies the proof
argument required by `expansionWeights`.  The maximum-load theorem gives
$$`
 K_\infty(\beta_n^{\mathrm{exp}})
 \le \frac{2\Delta(G_n)}{h_E(G_n)}
 \le \frac{2\Delta_0}{h_0}.
`
`maximumDegree` is nonnegative because it is the supremum of a nonempty
finite range of natural degrees; hence $`\Delta_0\ge0`, so division is
monotone in exactly the directions used above.  The mass objective is no
larger than the maximum-load objective, by the already proved finite-average
lemma.  Nonnegativity of both objectives turns the two pointwise constant
bounds into `IsBigO` witnesses with constant $`1+2\Delta_0/h_0`.

For the route term, `averageGraphDistance_le_pathMass` gives
$`\overline d(G_n)\le |\beta_n^{\mathcal R}|_E`; since
$`K_1=2|\beta|_E` and all quantities are nonnegative,
$`\overline d(G_n)\le1+K_1(\beta_n^{\mathcal R})`.  Encode this pointwise
comparison as an `IsBigO` relation with constant one and compose it, using
`IsBigO.trans`, with the packaged logarithmic-distance witness.  The
namespaced structure theorem simply projects the fields and calls the
parameterized theorem using `card_ge_two`, `degree_le`,
`expansionLower_pos`, `expansion_le`, and `log_le_averageDistance`, so the
conclusion is uniform over every supplied path system.  The `size_tendsto`,
`connected`, and `degreeBound_pos` fields record the conventional expander-
family interface; the certificate separation itself needs only the five
listed quantitative fields.
:::
