import SSSP.Local.RetainedOwnerSubtreeCountStep

/-! Physical subtree-count scatter preserves marks and adds exactly one child
subtotal at its actual parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem subtreeCountStep_pending (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v u : Fin G.n) :
    (subtreeCountStep input state v).val.pendingValue u=state.pendingValue u+
      (if (rootedOfTree T root).parent v=some u then state.pendingValue v else 0) :=by
  unfold subtreeCountStep
  simp only [Comp.bind_val',readRetainedScalar_val,Comp.bindCertified_val]
  split
  · rename_i isRoot
    have codeZero : (input.readParentCode v).val=0 :=by
      have h:=Comp.wordZeroGuard_val (input.readParentCode v).val
      rw [isRoot] at h
      exact of_decide_eq_true h.symm
    have rootEq : (rootedOfTree T root).parent v=none :=by
      have spec:=input.readParentCode_spec v
      rw [codeZero] at spec
      cases hp : (rootedOfTree T root).parent v with
      | none=>rfl
      | some p=>rw [hp] at spec;change 0=p.val+1 at spec;omega
    simp only [Comp.pure_val,rootEq,reduceCtorEq,↓reduceIte,Nat.add_zero]
  · rw [addParent_value]
    by_cases sameParent : (rootedOfTree T root).parent v=some u
    · simp only [sameParent,↓reduceIte]
    · simp only [sameParent,↓reduceIte,Nat.add_zero]

end SSSP.Local.RetainedOwnerResidual
