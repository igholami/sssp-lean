import SSSP.Local.RetainedOwnerBoundarySlotViews

/-! Decode both original pivot and parent-edge child handles from the actual
slot words. Both predecessor operations execute; no inverse lookup is used. The returned Option is a fixed-register sum view of the existing charged
empty/nonempty guard, immediately dispatched by its caller. It materializes
no fresh tag; payload words are read/decoded only in the nonempty branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure BoundaryHandle (n : ℕ) (root : Fin n) where
  pivot : Fin n
  child : Fin n
  nonroot : child≠root

@[inline] def readBoundaryHandle (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (pivotBound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (row : Fin G.n) : Comp (Option (BoundaryHandle G.n root)) :=
  (readRetainedScalar slot.pivots slot.pivots_owned row).bindCertified fun pivotCode pivot_eq=>
  Comp.bind (Comp.wordZeroGuard pivotCode) fun guard=>
    if empty : guard.val=true then Comp.pure none else
      have nonempty : slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≠0 :=by
        intro zero
        apply empty
        rw [guard.property,pivot_eq,readRetainedScalar_val,zero]
        rfl
      have pivotRange : 0<pivotCode ∧pivotCode≤G.n :=by
        rw [pivot_eq,readRetainedScalar_val]
        exact ⟨Nat.pos_of_ne_zero nonempty,pivotBound row⟩
      (Comp.wordSub pivotCode 1).bindCertified fun pivotOffset pivotOffset_eq=>
        let pivot : Fin G.n:=⟨pivotOffset,by rw [pivotOffset_eq,Comp.wordSub_val];omega⟩
        (readRetainedScalar slot.children slot.children_owned row).bindCertified fun code code_eq=>
          have witness : ∃child : Fin G.n,code=child.val+1 ∧child≠root :=by
            rw [code_eq,readRetainedScalar_val]
            exact slot.valid row nonempty
          have bounds : 0<code ∧code≤G.n :=by
            obtain ⟨child,same,missing⟩:=witness
            rw [same]
            have:=child.isLt
            omega
          (Comp.wordSub code 1).bindCertified fun offset offset_eq=>
            let child : Fin G.n:=⟨offset,by rw [offset_eq,Comp.wordSub_val];omega⟩
            have missing : child≠root :=by
              obtain ⟨actual,same,missing⟩:=witness
              have equal : child=actual:=Fin.ext (by change offset=actual.val;rw [offset_eq,Comp.wordSub_val,same,Nat.add_sub_cancel])
              rw [equal]
              exact missing
            Comp.pure (some ⟨pivot,child,missing⟩)

 theorem readBoundaryHandle_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input)
    (pivotBound : ∀row : Fin G.n,slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≤G.n)
    (row : Fin G.n) : (readBoundaryHandle input slot pivotBound row).cost≤12 :=by
  unfold readBoundaryHandle
  simp only [Comp.bindCertified_cost,readRetainedScalar_cost,Comp.bind_cost',Comp.wordZeroGuard_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bindCertified_cost,readRetainedScalar_cost,Comp.wordSub_cost,Comp.pure_cost];omega

end SSSP.Local.RetainedOwnerResidual
