import SSSP.Local.RetainedOwnerPivotPrefixStep

/-! Enumerate actual node IDs and append exactly those whose retained pivot
bit is true. A decreasing processed-count invariant proves append capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def collectPivotPrefix (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining : ℕ) (bound : remaining ≤ input.graph.nWord) (state : PivotPrefixState input)
    (budget : state.table.written+remaining ≤ G.n) : Comp (PivotPrefixState input) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard =>
    if stopped : guard.val=true then Comp.pure state else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      (Comp.emit .wordSub (remaining-1)).bindCertified fun previous previous_eq =>
        have before : previous<G.n :=by
          have size:=input.graph.nWord_eq
          simp only [Comp.emit_val] at previous_eq
          omega
        have nextBound : previous ≤ input.graph.nWord :=by
          simp only [Comp.emit_val] at previous_eq
          omega
        have room : state.table.written<G.n :=by omega
        (Comp.invoke fun _=>collectPivotAt input state ⟨previous,before⟩ room).bindCertified fun next next_eq =>
          have nextBudget : next.table.written+previous ≤ G.n :=by
            have growth:=collectPivotAt_written input state ⟨previous,before⟩ room
            rw [next_eq,Comp.invoke_val]
            simp only [Comp.emit_val] at previous_eq
            omega
          Comp.invoke fun _=>collectPivotPrefix input previous nextBound next nextBudget
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

 theorem collectPivotPrefix_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : PivotPrefixState input)
      (budget : state.table.written+remaining ≤ G.n),
      (collectPivotPrefix input remaining bound state budget).cost ≤ 15*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state budget
      rw [collectPivotPrefix]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state budget
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      have room : state.table.written<G.n :=by omega
      have stepBound:=collectPivotAt_cost input state position room
      have growth:=collectPivotAt_written input state position room
      have tailBound:=ih (by omega) (collectPivotAt input state position room).val (by omega)
      rw [collectPivotPrefix]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,
        Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(collectPivotAt input state position room).cost)+
        (1+(collectPivotPrefix input remaining (by omega) (collectPivotAt input state position room).val
          (by omega)).cost)))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
