import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import ComparatorAdaptiveNetworkRegret.BlueprintLayout
import ComparatorAdaptiveNetworkRegret.Chapters.Foundations
import ComparatorAdaptiveNetworkRegret.Chapters.GraphTV
import ComparatorAdaptiveNetworkRegret.Chapters.Transfer
import ComparatorAdaptiveNetworkRegret.Chapters.KT
import ComparatorAdaptiveNetworkRegret.Chapters.Counterexamples
import ComparatorAdaptiveNetworkRegret.Chapters.Topology
import ComparatorAdaptiveNetworkRegret.Chapters.Hilbert

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Comparator-Adaptive Network Regret — Formalization Blueprint" =>

:::blueprintLayout
:::

This Blueprint follows the definitions, results, and proof architecture of the
paper. Each chapter explains the checked argument at Mathlib level and links it
to the corresponding Lean declarations. The code panels expose completed Lean
proofs, not merely a statement surface.

The Blueprint covers the analytic and finite-graph theory. Empirical protocols
remain in the experiment code, while machine-model-dependent communication
claims are represented through their formal support and edge-count quantities.
Literature inputs not presently available in Mathlib are represented by
explicit proof-carrying structures rather than project-local axioms.

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.Foundations}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.GraphTV}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.Transfer}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.KT}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.Counterexamples}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.Topology}

{include 0 ComparatorAdaptiveNetworkRegret.Chapters.Hilbert}

{blueprint_graph}
{blueprint_summary}
