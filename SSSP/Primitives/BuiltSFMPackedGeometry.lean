import SSSP.Primitives.BuiltSFMPackedForest

/-! Query-time geometry follows from the roots and count returned by the
executed initializer. It is never supplied as an independent routing promise. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace BuiltSFMPackedForest

theorem root_complete {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (q : Fin slots) (active : q.val*parameters.width < slots) :
    out.forest.state.layout.routing.CompleteTree
      ⟨(out.forest.roots.view q).val,by rw [out.geometry.2.1];exact (out.forest.roots.view q).isLt⟩
      (q.val*parameters.width) parameters.height := by
  have earlier : q.val< out.forest.componentCount := by
    by_contra absent
    have order : out.forest.componentCount ≤ q.val := by omega
    have product:=Nat.mul_le_mul_right parameters.width order
    have coverage:=out.geometry.2.2.2.2
    omega
  exact out.geometry.1.trees q earlier (by rw [out.geometry.2.1];exact (out.forest.roots.view q).isLt)

theorem componentCount_positive {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (positive : 0< slots) : 0< out.forest.componentCount := by
  have coverage:=out.geometry.2.2.2.2
  by_contra empty
  have zero : out.forest.componentCount=0 := by omega
  rw [zero,Nat.zero_mul] at coverage
  omega

end BuiltSFMPackedForest
end SSSP.Primitives
