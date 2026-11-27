import SSSP.Primitives.SFMPackedRoutingPrefix

/-! Routing-prefix preservation through readonly-layout rebuilds and the
actual scalar root-table write. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives

theorem PackedRoutingPrefix.empty {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live) (parameters : SFMPackedComponentParameters) :
    PackedRoutingPrefix state roots parameters 0 := by
  constructor <;> intro q earlier <;> omega

theorem PackedRoutingPrefix.layout_transfer {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live}
    (roots : SFMHandleColumn capacity slots (4*slots) live) (parameters : SFMPackedComponentParameters) (count : ℕ)
    (invariant : PackedRoutingPrefix before roots parameters count) (layoutEq : after.layout=before.layout) :
    PackedRoutingPrefix after roots parameters count := by
  refine ⟨invariant.positions,?_⟩
  intro q earlier
  rw [layoutEq]
  exact invariant.trees q earlier

theorem PackedRoutingPrefix.extend {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live) (parameters : SFMPackedComponentParameters)
    (count cursor : ℕ) (countBound : count<slots) (cursorBound : cursor<4*slots)
    (invariant : PackedRoutingPrefix state roots parameters count)
    (cursorEq : cursor=count*parameters.nodeCount)
    (currentTree : state.layout.CompleteTreeWord cursor (count*parameters.width) parameters.height) :
    PackedRoutingPrefix state (roots.write ⟨count,countBound⟩ ⟨cursor,cursorBound⟩).val parameters (count+1) := by
  let index : Fin slots := ⟨count,countBound⟩
  let stored : Fin (4*slots) := ⟨cursor,cursorBound⟩
  constructor
  · intro q bound
    by_cases current : q.val=count
    · have same : q=index := Fin.ext current
      subst q
      rw [SFMHandleColumn.write_same]
      exact cursorEq
    · have earlier : q.val<count := by omega
      have different : index≠q := by intro h;have hv:=congrArg Fin.val h;dsimp only [index] at hv;omega
      rw [SFMHandleColumn.write_other roots index q stored different]
      exact invariant.positions q earlier
  · intro q bound
    by_cases current : q.val=count
    · have same : q=index := Fin.ext current
      subst q
      rw [SFMHandleColumn.write_same]
      exact currentTree
    · have earlier : q.val<count := by omega
      have different : index≠q := by intro h;have hv:=congrArg Fin.val h;dsimp only [index] at hv;omega
      rw [SFMHandleColumn.write_other roots index q stored different]
      exact invariant.trees q earlier

end SSSP.Primitives
