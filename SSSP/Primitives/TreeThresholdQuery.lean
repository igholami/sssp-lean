import SSSP.Primitives.TreeForest

set_option autoImplicit false
namespace SSSP.Primitives.RootedForest

/-- A monotone reconstruction-tree height query is precisely a common
ancestor threshold test. The LCA supplies the least such height. -/
theorem lca_height_le_iff {k : ℕ} (F : RootedForest k) (height : Fin k → ℝ)
    (hmon : ∀ a b, F.IsAncestor a b → height b ≤ height a)
    {u v w : Fin k} (hw : F.lca u v = some w) (threshold : ℝ) :
    height w ≤ threshold ↔ ∃ a,
      F.IsAncestor a u ∧ F.IsAncestor a v ∧ height a ≤ threshold := by
  constructor
  · intro h
    exact ⟨w,(F.lca_is_common_ancestor hw).1,(F.lca_is_common_ancestor hw).2,h⟩
  · rintro ⟨a,hau,hav,ha⟩
    exact (hmon a w (F.lca_isAncestor_of_common hw hau hav)).trans ha

end SSSP.Primitives.RootedForest
