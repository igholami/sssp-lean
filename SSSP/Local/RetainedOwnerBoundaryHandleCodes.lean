import SSSP.Local.RetainedOwnerBoundaryHandleRead

/-! Returned pivot/child IDs are exactly the predecessor-decoded cell words. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem readBoundaryHandle_codes (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (bound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (row : Fin G.n) (handle : BoundaryHandle G.n root)
    (found : (readBoundaryHandle input slot bound row).val=some handle) :
    slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)=handle.pivot.val+1 ∧
      slot.children.cells[row.val]'(by rw [slot.children.size_eq];exact row.isLt)=handle.child.val+1 :=by
  by_cases empty : slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)=0
  · simp [readBoundaryHandle,Comp.bindCertified_val,readRetainedScalar_val,Comp.bind_val',
      Comp.wordZeroGuard_val,empty,Comp.pure_val] at found
  · have childPositive : 0<slot.children.cells[row.val]'(by rw [slot.children.size_eq];exact row.isLt) :=by
      obtain ⟨child,same,missing⟩:=slot.valid row empty
      rw [same]
      omega
    unfold readBoundaryHandle at found
    simp only [Comp.bindCertified_val,readRetainedScalar_val,Comp.bind_val',Comp.wordZeroGuard_val,
      empty,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.wordSub_val,Comp.pure_val] at found
    have shape:=Option.some.inj found
    have pivot:=congrArg (fun h : BoundaryHandle G.n root=>h.pivot.val) shape
    have child:=congrArg (fun h : BoundaryHandle G.n root=>h.child.val) shape
    simp only at pivot child
    constructor <;> omega

end SSSP.Local.RetainedOwnerResidual
