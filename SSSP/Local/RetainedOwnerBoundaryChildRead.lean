import SSSP.Local.RetainedOwnerBoundaryPairRun
import SSSP.Local.RetainedOwnerBoundaryBounds

/-! Actual two-column slot reader. The child word is decoded from returned
cell data; erased witnesses certify its bound and nonroot property. The returned Option is a fixed-register sum view of the existing charged
empty/nonempty guard, immediately dispatched by its caller. It materializes
no fresh tag; payload words are read/decoded only in the nonempty branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure RetainedBoundarySlot (input : RetainedMSTSelectionInput G T root capacity live) where
  pivots : RetainedScalarArray capacity ℕ G.n
  children : RetainedScalarArray capacity ℕ G.n
  pivots_owned : ScalarArrayOwnership live pivots
  children_owned : ScalarArrayOwnership live children
  valid : ∀row : Fin G.n,pivots.cells[row.val]'(by rw [pivots.size_eq];exact row.isLt)≠0→
    ∃child : Fin G.n,children.cells[row.val]'(by rw [children.size_eq];exact row.isLt)=child.val+1 ∧child≠root

 theorem boundaryEvent_nonroot (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) (child component pivot : Fin G.n)
    (event : boundaryEvent input source child=some (component,pivot)) : child≠root :=by
  intro same
  subst child
  have parent : (rootedOfTree T root).parent root=none:=(treeParent_eq_none_iff T root root).mpr rfl
  simp only [boundaryEvent,parent] at event
  contradiction

@[inline] def readBoundaryChild (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input) (row : Fin G.n) : Comp (Option {child : Fin G.n // child≠root}) :=
  (readRetainedScalar slot.pivots slot.pivots_owned row).bindCertified fun pivotCode pivot_eq=>
  Comp.bind (Comp.wordZeroGuard pivotCode) fun guard=>
    if empty : guard.val=true then Comp.pure none else
      have nonempty : slot.pivots.cells[row.val]'(by rw [slot.pivots.size_eq];exact row.isLt)≠0 :=by
        intro zero
        apply empty
        rw [guard.property,pivot_eq,readRetainedScalar_val,zero]
        rfl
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
          Comp.pure (some ⟨child,missing⟩)

 theorem readBoundaryChild_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (slot : RetainedBoundarySlot input) (row : Fin G.n) : (readBoundaryChild input slot row).cost≤11 :=by
  unfold readBoundaryChild
  simp only [Comp.bindCertified_cost,readRetainedScalar_cost,Comp.bind_cost',Comp.wordZeroGuard_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bindCertified_cost,readRetainedScalar_cost,Comp.wordSub_cost,Comp.pure_cost];omega

end SSSP.Local.RetainedOwnerResidual
