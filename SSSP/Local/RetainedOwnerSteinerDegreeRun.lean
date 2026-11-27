import SSSP.Local.RetainedOwnerSteinerDegreeStep

/-! Scan each actual vertex once and scatter the degrees of active parent edges.
No edge-list or neighbor-list view is traversed by this implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def runSteinerDegrees (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks remaining : ℕ) (bound : remaining ≤ input.graph.nWord) (state : DegreeState input) : Comp (DegreeState input) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard =>
    if stopped : guard.val=true then Comp.pure state else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      (Comp.emit .wordSub (remaining-1)).bindCertified fun previous previous_eq =>
        have before : previous < G.n :=by
          have size:=input.graph.nWord_eq
          simp only [Comp.emit_val] at previous_eq
          omega
        have nextBound : previous ≤ input.graph.nWord :=by
          simp only [Comp.emit_val] at previous_eq
          omega
        Comp.bind (Comp.invoke fun _=>steinerDegreeStep input totalMarks state ⟨previous,before⟩) fun next =>
          Comp.invoke fun _=>runSteinerDegrees input totalMarks previous nextBound next
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

 theorem runSteinerDegrees_cost (input : RetainedMSTSelectionInput G T root capacity live) (totalMarks : ℕ) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : DegreeState input),
      (runSteinerDegrees input totalMarks remaining bound state).cost ≤ 38*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [runSteinerDegrees]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      have stepBound:=steinerDegreeStep_cost input totalMarks state position
      have tailBound:=ih (by omega) (steinerDegreeStep input totalMarks state position).val
      rw [runSteinerDegrees]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
        Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(steinerDegreeStep input totalMarks state position).cost)+
        (1+(runSteinerDegrees input totalMarks remaining (by omega)
          (steinerDegreeStep input totalMarks state position).val).cost)))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
