import SSSP.Local.RetainedOwnerResidualRun

/-! The owner pass mutates cells in place and never changes either live span. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[simp] theorem addParent_pending_span (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v : Fin G.n) (code residual : ℕ)
    (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1))
    (positive : 0<code) :
    (addParent input state v code residual same positive).val.pending.span=state.pending.span :=by
  unfold addParent
  exact State.setPending_span _ _ _

@[simp] theorem addParent_marked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (v : Fin G.n) (code residual : ℕ)
    (same : code=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1))
    (positive : 0<code) :
    (addParent input state v code residual same positive).val.marked=state.marked :=rfl

 theorem step_spans (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ)
    (state : State input) (v : Fin G.n) :
    (step input blockWord state v).val.pending.span=state.pending.span ∧
    (step input blockWord state v).val.marked.span=state.marked.span :=by
  unfold step
  simp only [Comp.bind_val',Comp.bindCertified_val,Comp.emit_val]
  split <;> simp only [Comp.pure_val,State.setMarked_pending,State.setMarked_span,
    addParent_pending_span,addParent_marked,and_self]

 theorem run_spans (input : RetainedMSTSelectionInput G T root capacity live) (blockWord : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : State input),
    (run input blockWord remaining bound state).val.pending.span=state.pending.span ∧
    (run input blockWord remaining bound state).val.marked.span=state.marked.span :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [run]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,and_self]
  | succ remaining ih=>
      intro bound state
      rw [run]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,
        Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_val]
      have hstep:=step_spans input blockWord state
        (input.readOrder ⟨remaining,by have:=input.graph.nWord_eq;omega⟩).val
      have htail:=ih (by omega) (step input blockWord state
        (input.readOrder ⟨remaining,by have:=input.graph.nWord_eq;omega⟩).val).val
      exact ⟨htail.1.trans hstep.1,htail.2.trans hstep.2⟩

end SSSP.Local.RetainedOwnerResidual
