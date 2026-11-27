import SSSP.Primitives.SFMStateRefresh

/-! Exact member-pointer writes performed by the physical exposed-node scan.
Only positions in the refreshed interval receive this retained node handle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshNode_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val < (state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val ≤ slots) (i : Fin slots) :
    (state.refreshNode node proper bounded).val.nodeOf.view i=
      if (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val
      then node else state.nodeOf.view i := by
  simp only [refreshNode,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.wordSub_val,Comp.pure_val,withNodeColumns]
  rw [fillSFMHandleRange_view]
  have interval : (state.layout.lower.view node).val+
      ((state.layout.upper.view node).val-(state.layout.lower.view node).val)=
      (state.layout.upper.view node).val := by omega
  rw [interval]

end RegisterDyadicState
end SSSP.Primitives
