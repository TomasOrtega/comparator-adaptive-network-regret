import Lake
open Lake DSL

require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint" @ "v4.34.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.34.0"

package ComparatorAdaptiveNetworkRegret where
  precompileModules := false
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`experimental.module, true⟩
  ]

@[default_target]
lean_lib ComparatorAdaptiveNetworkRegret where
