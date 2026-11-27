import SSSP.Primitives.SFMDescriptorExposedMinimum

/-! Rebuild correctness follows the paper's two cases: exposed rows are
rescanned, while reused rows retain their proved cached minima. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem refreshDescriptorNodes_mixed_minima {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor count : ℕ)
    (bounded : cursor+count ≤ state.arena.contents.table.written)
    (valid : DescriptorRangeValid state cursor count bounded)
    (cached : ∀ j (hj : cursor ≤ j) (hi : j < cursor+count),
      ¬(clipLower ≤ (state.layout.lower.view (descriptorNodeAt state j (by omega))).val ∧
        (state.layout.upper.view (descriptorNodeAt state j (by omega))).val ≤ clipUpper) →
      NodeMinimumWordCorrect state (descriptorNodeWord state j))
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor count bounded).val=some updated) :
    ∀ j,cursor ≤ j → j < cursor+count → NodeMinimumWordCorrect updated (descriptorNodeWord state j) := by
  intro j hj hi
  by_cases exposed : clipLower ≤ (state.layout.lower.view (descriptorNodeAt state j (by omega))).val ∧
      (state.layout.upper.view (descriptorNodeAt state j (by omega))).val ≤ clipUpper
  · exact state.refreshDescriptorNodes_exposed_minimum clipLower clipUpper cursor count bounded valid j hj hi exposed updated run
  · exact state.refreshDescriptorNodes_preserves_minimum clipLower clipUpper cursor count bounded
      (descriptorNodeWord state j) updated run (cached j hj hi exposed)

end RegisterDyadicState
end SSSP.Primitives
