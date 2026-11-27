import SSSP.Primitives.TreeForest

/-! Input adjacency arrays for the concrete static tree-query implementations.
This module introduces no external algorithm assumptions. -/
set_option autoImplicit false
namespace SSSP.External
open SSSP.Model SSSP.Primitives

/-- Supplied adjacency arrays for the rooted tree; constructing these from a
parent array is an application-side preprocessing step, not an imported claim. -/
structure StaticTreeInput {n : ℕ} (F : RootedForest n) where
  children : Fin n → List (Fin n)
  children_mem : ∀ p v, v ∈ children p ↔ F.parent v = some p
  children_nodup : ∀ p, (children p).Nodup
  children_size : (∑ p : Fin n, (children p).length) ≤ n

end SSSP.External
