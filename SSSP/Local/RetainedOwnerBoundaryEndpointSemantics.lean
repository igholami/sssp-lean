import SSSP.Local.RetainedOwnerBoundaryEndpointValue
import SSSP.Local.RetainedOwnerBoundaryHandleCodes
import SSSP.Local.RetainedOwnerBoundarySlotViews

/-! A returned endpoint lies in the named deleted component. The event and
all tree reasoning are erased certificates of the actual slot reads. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem boundaryEvent_endpoint (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) (row : Fin G.n) (handle : BoundaryHandle G.n root)
    (event : boundaryEvent input source handle.child=some (row,handle.pivot)) :
    source.source.markedValue handle.pivot=true ∧
    let endpoint := if source.source.markedValue handle.child then
      (readOwnerParentNonroot input handle.child handle.nonroot).val else handle.child
    source.source.markedValue endpoint=false ∧source.labelValue endpoint=row :=by
  have parent:=readOwnerParentNonroot_val input handle.child handle.nonroot
  unfold boundaryEvent at event
  rw [parent] at event
  cases childMarked : source.source.markedValue handle.child <;>
    cases parentMarked : source.source.markedValue
      (readOwnerParentNonroot input handle.child handle.nonroot).val <;>
    simp_all
  all_goals simpa only [event.2] using event.1

 theorem readBoundaryEndpoint_member (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) (slot : RetainedBoundarySlot input)
    (bound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (events : ∀row pivot,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)=pivot.val+1→
      ∃child : Fin G.n,slot.children.cells[row.val]'(by rw [slot.children.size_eq];exact row.isLt)=child.val+1 ∧
        boundaryEvent input source child=some (row,pivot))
    (row : Fin G.n) (endpoint : BoundaryEndpoint G.n root)
    (found : (readBoundaryEndpoint input slot bound source.source.marked source.source.marked_owned row).val=some endpoint) :
    source.source.markedValue endpoint.handle.pivot=true ∧
      source.source.markedValue endpoint.vertex=false ∧source.labelValue endpoint.vertex=row :=by
  rw [readBoundaryEndpoint_val] at found
  cases seen : (readBoundaryHandle input slot bound row).val with
  | none=>simp only [seen] at found; cases found
  | some handle=>
      have codes:=readBoundaryHandle_codes input slot bound row handle seen
      obtain ⟨child,childCode,event⟩:=events row handle.pivot codes.1
      have same : child=handle.child:=Fin.ext (by omega)
      subst child
      have facts:=boundaryEvent_endpoint input source row handle event
      simp only [seen] at found
      split at found <;> rename_i bit
      · cases Option.some.inj found
        simpa [bit] using facts
      · cases Option.some.inj found
        simpa [bit] using facts

end SSSP.Local.RetainedOwnerResidual
