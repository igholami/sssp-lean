import SSSP.Local.RetainedOwnerComponentStep

/-! Forward traversal of the retained parent-before-child order. All loop
control, order reads and scalar writes are included in the returned trace. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def scanComponents (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining cursor : ℕ) (frame : cursor+remaining=input.graph.nWord) (state : ComponentState input) :
    Comp (ComponentState input) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard=>
    if stopped : guard.val=true then Comp.pure state else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      have indexBound : cursor<G.n :=by have:=input.graph.nWord_eq;omega
      (Comp.wordSub remaining 1).bindCertified fun previous previous_eq=>
      Comp.bind (input.readOrder ⟨cursor,indexBound⟩) fun vertex=>
      Comp.bind (Comp.invoke fun _=>componentStep input state vertex) fun next=>
      (Comp.wordAdd cursor 1).bindCertified fun advanced advanced_eq=>
        have nextFrame : advanced+previous=input.graph.nWord :=by
          rw [previous_eq,advanced_eq,Comp.wordSub_val,Comp.wordAdd_val]
          omega
        Comp.invoke fun _=>scanComponents input previous advanced nextFrame next
termination_by remaining
decreasing_by
  rw [previous_eq,Comp.wordSub_val]
  omega

 theorem scanComponents_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining cursor (frame : cursor+remaining=input.graph.nWord) (state : ComponentState input),
    (scanComponents input remaining cursor frame state).cost≤36*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro cursor frame state
      rw [scanComponents]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,
        ↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro cursor frame state
      have indexBound : cursor<G.n :=by have:=input.graph.nWord_eq;omega
      let vertex:=(input.readOrder ⟨cursor,indexBound⟩).val
      let next:=(componentStep input state vertex).val
      have nextFrame : cursor+1+remaining=input.graph.nWord :=by omega
      have step:=componentStep_cost input state vertex
      have tail:=ih (cursor+1) nextFrame next
      rw [scanComponents]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,
        Comp.wordSub_cost,Comp.wordSub_val,Nat.add_sub_cancel,RetainedMSTSelectionInput.readOrder_cost,
        Comp.invoke_cost,Comp.invoke_val,Comp.wordAdd_cost,Comp.wordAdd_val]
      change 2+(1+(4+((1+(componentStep input state vertex).cost)+
        (1+(1+(scanComponents input remaining (cursor+1) nextFrame next).cost)))))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
