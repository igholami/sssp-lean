import SSSP.Local.RetainedOwnerBoundaryHandleRead
import SSSP.Local.RetainedOwnerParentNonroot

/-! Read a boundary pivot, its original edge-child handle, and the nonpivot
endpoint of that edge. Every vertex comes from returned scalar reads. The returned Option is a fixed-register sum view of the existing charged
empty/nonempty guard, immediately dispatched by its caller. It materializes
no fresh tag; payload words are read/decoded only in the nonempty branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure BoundaryEndpoint (n : ℕ) (root : Fin n) where
  handle : BoundaryHandle n root
  vertex : Fin n

@[inline] def readBoundaryEndpoint (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (pivotBound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (marked : RetainedScalarArray capacity Bool G.n) (marked_owned : ScalarArrayOwnership live marked)
    (row : Fin G.n) : Comp (Option (BoundaryEndpoint G.n root)) :=
  Comp.bind (readBoundaryHandle input slot pivotBound row) fun out=>
  Comp.bind (Comp.branchValue out) fun present=>
    match present with
    | none=>Comp.pure none
    | some handle=>
      Comp.bind (readRetainedScalar marked marked_owned handle.child) fun bit=>
      Comp.bind (Comp.branchValue bit) fun pivot=>
        if pivot then
          Comp.bind (readOwnerParentNonroot input handle.child handle.nonroot) fun parent=>
            Comp.pure (some ⟨handle,parent⟩)
        else Comp.pure (some ⟨handle,handle.child⟩)

 theorem readBoundaryEndpoint_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (pivotBound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (marked : RetainedScalarArray capacity Bool G.n) (marked_owned : ScalarArrayOwnership live marked)
    (row : Fin G.n) : (readBoundaryEndpoint input slot pivotBound marked marked_owned row).cost≤23 :=by
  have read:=readBoundaryHandle_cost input slot pivotBound row
  unfold readBoundaryEndpoint
  simp only [Comp.bind_cost',Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
    split
    · simp only [Comp.bind_cost',readOwnerParentNonroot_cost,Comp.pure_cost];omega
    · simp only [Comp.pure_cost];omega

end SSSP.Local.RetainedOwnerResidual
