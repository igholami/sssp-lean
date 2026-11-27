import SSSP.Local.RetainedOwnerBoundaryEndpoint

/-! Value view of the actual endpoint dispatch; only erased proofs use it. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem readBoundaryEndpoint_val (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (bound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (marked : RetainedScalarArray capacity Bool G.n) (owned : ScalarArrayOwnership live marked) (row : Fin G.n) :
    (readBoundaryEndpoint input slot bound marked owned row).val=
      match (readBoundaryHandle input slot bound row).val with
      | none=>none
      | some handle=>if marked.cells[handle.child.val]'(by rw [marked.size_eq];exact handle.child.isLt) then
          some ⟨handle,(readOwnerParentNonroot input handle.child handle.nonroot).val⟩
        else some ⟨handle,handle.child⟩ :=by
  unfold readBoundaryEndpoint
  simp only [Comp.bind_val',Comp.branchValue_val]
  cases found : (readBoundaryHandle input slot bound row).val with
  | none=>simp only [found,Comp.pure_val]
  | some handle=>
      simp only [found,Comp.bind_val',Comp.branchValue_val,readRetainedScalar_val]
      split <;> simp only [Comp.bind_val',Comp.pure_val]

end SSSP.Local.RetainedOwnerResidual
