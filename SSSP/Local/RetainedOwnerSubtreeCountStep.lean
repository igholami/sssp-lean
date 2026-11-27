import SSSP.Local.RetainedOwnerParentSemantics
import SSSP.Local.RetainedOwnerMarkCount

/-! Parent scatter for A₀ subtree counts. The mark column is readonly. A first
linear pass sets each pending cell to its own mark bit; this step adds the
completed child subtotal to its actual retained parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def resetMarkCountAt (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (zeroWord : ℕ) (v : Fin G.n) : Comp (State input) :=
  Comp.bind (readRetainedScalar state.marked state.marked_owned v) fun marked =>
  Comp.bind (incrementMarked marked zeroWord) fun own =>state.setPending v own

@[simp] theorem resetMarkCountAt_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (zeroWord : ℕ) (v : Fin G.n) :
    (resetMarkCountAt input state zeroWord v).cost=10 :=by
  simp only [resetMarkCountAt,Comp.bind_cost',readRetainedScalar_cost,incrementMarked_cost,State.setPending_cost]

@[inline] def subtreeCountStep (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v : Fin G.n) : Comp (State input) :=
  Comp.bind (readRetainedScalar state.pending state.pending_owned v) fun subtotal =>
  (input.readParentCode v).bindCertified fun code code_eq =>
  Comp.bind (Comp.wordZeroGuard code) fun guard =>
    if h : guard.val=true then Comp.pure state else
      have positive : 0<code :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply h
        rw [guard.property,zero]
        rfl
      addParent input state v code subtotal (code_eq.trans (input.readParentCode_spec v)) positive

 theorem subtreeCountStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v : Fin G.n) : (subtreeCountStep input state v).cost≤20 :=by
  unfold subtreeCountStep
  simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.bindCertified_cost,
    RetainedMSTSelectionInput.readParentCode_cost,Comp.wordZeroGuard_cost]
  split <;> simp only [Comp.pure_cost,addParent_cost] <;> omega

 theorem subtreeCountStep_marked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v : Fin G.n) : (subtreeCountStep input state v).val.marked=state.marked :=by
  unfold subtreeCountStep
  simp only [Comp.bind_val',Comp.bindCertified_val]
  split <;> simp only [Comp.pure_val,addParent_marked]

end SSSP.Local.RetainedOwnerResidual
