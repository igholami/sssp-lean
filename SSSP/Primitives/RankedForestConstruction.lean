import SSSP.Primitives.ParentDepthConstruction
import SSSP.Primitives.TreeForest

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- A proof-only target for the actual parent-depth sweep. -/
noncomputable def rankedParentDepth {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (v : Fin n) : ℕ :=
  match hp : parent v with
  | none => 0
  | some p => rankedParentDepth parent rank hrank p + 1
termination_by rank v
decreasing_by exact hrank v p hp

theorem rankedParentDepth_rec {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (v : Fin n) :
    rankedParentDepth parent rank hrank v = match parent v with
      | none => 0
      | some p => rankedParentDepth parent rank hrank p + 1 := by
  rw [rankedParentDepth]
  cases parent v <;> rfl

/-- Construct the forest's stored depth array by actual parent-order and depth
sweeps. The recursive mathematical depth above is used only to verify the result. -/
noncomputable def buildRankedForest {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    Comp (RootedForest n) :=
by
  let run := buildParentDepths parent rank hrank
  have he : run.val = rankedParentDepth parent rank hrank :=
    buildParentDepths_correct parent rank hrank
      (rankedParentDepth parent rank hrank) (rankedParentDepth_rec parent rank hrank)
  let F : RootedForest n := {
    parent := parent
    depth := run.val
    depth_root := by
      intro v hp
      rw [he,rankedParentDepth_rec,hp]
    depth_parent := by
      intro v p hp
      rw [he,rankedParentDepth_rec,hp]
  }
  exact { val := F, trace := run.trace }

@[simp] theorem buildRankedForest_parent {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (buildRankedForest parent rank hrank).val.parent = parent := rfl

theorem buildRankedForest_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (buildRankedForest parent rank hrank).cost ≤ 27 * n + 1 :=
  buildParentDepths_cost parent rank hrank

end SSSP.Primitives
