import SSSP.Local.RetainedOwnerResidualStepSemantics

/-! Each residual is added precisely to its actual rooted-tree parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem addParent_value (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v u : Fin G.n) (code residual : ℕ)
    (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1))
    (positive : 0<code) :
    (addParent input state v code residual same positive).val.pendingValue u=
      if (rootedOfTree T root).parent v=some u then state.pendingValue u+residual else state.pendingValue u :=by
  cases parentEq : (rootedOfTree T root).parent v with
  | none=>
      rw [parentEq] at same
      change code=0 at same
      omega
  | some p=>
      rw [parentEq] at same
      change code=p.val+1 at same
      subst code
      unfold addParent
      simp only [Comp.emit_val,parentEq,Nat.add_sub_cancel,readRetainedScalar_val]
      change (state.setPending p (state.pendingValue p+residual)).val.pendingValue u=_
      rw [State.setPending_value]
      by_cases sameVertex : p=u
      · subst u
        simp only [ite_true]
      · simp only [sameVertex,↓reduceIte,Option.some.injEq]

 theorem step_pending_value (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ)
    (state : State input) (v u : Fin G.n) :
    (step input blockWord state v).val.pendingValue u=state.pendingValue u+
      (if (rootedOfTree T root).parent v=some u then
        (if blockWord ≤ state.pendingValue v then 0 else state.pendingValue v) else 0) :=by
  unfold step
  simp only [Comp.bind_val',readRetainedScalar_val,Comp.emit_val,Comp.bindCertified_val,
    selectResidual_val]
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
    simp only [Comp.pure_val,State.pendingValue,State.setMarked_pending,rootEq,
      reduceCtorEq,↓reduceIte,Nat.add_zero]
  · rw [addParent_value]
    simp only [State.pendingValue,State.setMarked_pending]
    by_cases sameParent : (rootedOfTree T root).parent v=some u
    · simp only [sameParent,↓reduceIte,decide_eq_true_eq]
    · simp only [sameParent,↓reduceIte,Nat.add_zero]

end SSSP.Local.RetainedOwnerResidual
