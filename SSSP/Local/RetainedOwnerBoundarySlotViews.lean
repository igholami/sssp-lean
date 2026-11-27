import SSSP.Local.RetainedOwnerBoundaryChildRead

/-! Administrative two-column views of the actual current boundary slots.
Natural predecessor arithmetic below occurs solely inside erased validity
proofs; the reader executes its own counted predecessor instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def firstBoundarySlot (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state) :
    RetainedBoundarySlot input := {
  pivots:=state.firstPivot
  children:=state.firstChild
  pivots_owned:=state.firstPivot_owned
  children_owned:=state.firstChild_owned
  valid:=by
    intro row nonempty
    change state.firstValue row≠0 at nonempty
    have bound:=(bounded row).1
    have existsPivot : ∃pivot : Fin G.n,state.firstValue row=pivot.val+1 :=by
      refine ⟨⟨state.firstValue row-1,by omega⟩,?_⟩
      change state.firstValue row=state.firstValue row-1+1
      omega
    obtain ⟨pivot,code⟩:=existsPivot
    obtain ⟨child,edge,event⟩:=(pairs row pivot).1 code
    exact ⟨child,edge,boundaryEvent_nonroot input state.components child row pivot event⟩ }

@[inline] def secondBoundarySlot (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (pairs : BoundaryState.PairsValid state.components state) :
    RetainedBoundarySlot input := {
  pivots:=state.secondPivot
  children:=state.secondChild
  pivots_owned:=state.secondPivot_owned
  children_owned:=state.secondChild_owned
  valid:=by
    intro row nonempty
    change state.secondValue row≠0 at nonempty
    have bound:=(bounded row).2.2.1
    have existsPivot : ∃pivot : Fin G.n,state.secondValue row=pivot.val+1 :=by
      refine ⟨⟨state.secondValue row-1,by omega⟩,?_⟩
      change state.secondValue row=state.secondValue row-1+1
      omega
    obtain ⟨pivot,code⟩:=existsPivot
    obtain ⟨child,edge,event⟩:=(pairs row pivot).2 code
    exact ⟨child,edge,boundaryEvent_nonroot input state.components child row pivot event⟩ }

end SSSP.Local.RetainedOwnerResidual
