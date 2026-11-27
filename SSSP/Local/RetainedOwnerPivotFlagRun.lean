import SSSP.Local.RetainedOwnerPivotFlags

/-! Read each actual vertex once and update its retained pivot flag. The
completed scalar degree column remains readonly throughout this pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def runPivotFlags (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining : ℕ) (bound : remaining ≤ input.graph.nWord) (state : DegreeState input) : Comp (DegreeState input) :=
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
        Comp.bind (Comp.invoke fun _=>pivotFlagStep input state ⟨previous,before⟩) fun next =>
          Comp.invoke fun _=>runPivotFlags input previous nextBound next
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

 theorem runPivotFlags_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : DegreeState input),
      (runPivotFlags input remaining bound state).cost ≤ 19*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [runPivotFlags]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      have stepBound:=pivotFlagStep_cost input state position
      have tailBound:=ih (by omega) (pivotFlagStep input state position).val
      rw [runPivotFlags]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
        Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,
        Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(pivotFlagStep input state position).cost)+
        (1+(runPivotFlags input remaining (by omega)
          (pivotFlagStep input state position).val).cost)))≤_
      omega

noncomputable def buildPivotFlags (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : DegreeState input) : Comp (DegreeState input) :=
  input.graph.readNodeCount.bindCertified fun count same =>
    have bound : count ≤ input.graph.nWord :=by
      rw [ReadonlyGraphInput.readNodeCount_val] at same
      rw [same,input.graph.nWord_eq]
    Comp.invoke fun _=>runPivotFlags input count bound initial

 theorem buildPivotFlags_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (initial : DegreeState input) : (buildPivotFlags input initial).cost ≤ 19*input.graph.nWord+4 :=by
  unfold buildPivotFlags
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,ReadonlyGraphInput.readNodeCount_val,
    Comp.invoke_cost]
  have h:=runPivotFlags_cost input G.n (by rw [input.graph.nWord_eq]) initial
  conv_rhs=>rw [input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
