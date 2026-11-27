import SSSP.Local.RetainedOwnerComponentRun
import SSSP.Local.RetainedOwnerComponentInvariant

/-! The complete physical forward scan computes every mathematical solution
of the component recurrence. The recurrence is an erased correctness contract. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem scanComponents_invariant (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining cursor (frame : cursor+remaining=input.graph.nWord) (state : ComponentState input)
      (target : Fin G.n→Fin G.n) (recurrence : ComponentRecurrence input state.source target)
      (correct : ∀u,input.order.cells.toList.idxOf u<cursor→state.labelValue u=target u),
    (scanComponents input remaining cursor frame state).val.source=state.source ∧
      ∀u,input.order.cells.toList.idxOf u<cursor+remaining→
        (scanComponents input remaining cursor frame state).val.labelValue u=target u :=by
  intro remaining
  induction remaining with
  | zero=>
      intro cursor frame state target recurrence correct
      rw [scanComponents]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,Nat.add_zero]
      exact ⟨trivial,correct⟩
  | succ remaining ih=>
      intro cursor frame state target recurrence correct
      have indexBound : cursor<G.n :=by have:=input.graph.nWord_eq;omega
      let vertex:=(input.readOrder ⟨cursor,indexBound⟩).val
      let next:=(componentStep input state vertex).val
      have nextFrame : cursor+1+remaining=input.graph.nWord :=by omega
      have sourceEq : next.source=state.source:=componentStep_source input state vertex
      have nextRecurrence : ComponentRecurrence input next.source target :=by rw [sourceEq];exact recurrence
      have nextCorrect : ∀u,input.order.cells.toList.idxOf u<cursor+1→next.labelValue u=target u :=
        componentStep_invariant input state target recurrence cursor indexBound correct
      have tail:=ih (cursor+1) nextFrame next target nextRecurrence nextCorrect
      rw [scanComponents]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val,Comp.wordAdd_val]
      change (scanComponents input remaining (cursor+1) nextFrame next).val.source=state.source ∧_
      exact ⟨tail.1.trans sourceEq,fun u hu=>tail.2 u (by omega)⟩

 theorem scanComponents_complete (input : RetainedMSTSelectionInput G T root capacity live)
    (state : ComponentState input) (target : Fin G.n→Fin G.n)
    (recurrence : ComponentRecurrence input state.source target) (v : Fin G.n) :
    (scanComponents input input.graph.nWord 0 (Nat.zero_add _) state).val.labelValue v=target v :=by
  have result:=scanComponents_invariant input input.graph.nWord 0 (Nat.zero_add _) state target recurrence
    (fun u impossible=>False.elim (Nat.not_lt_zero _ impossible))
  apply result.2
  have member : v∈input.order.cells.toList:=input.order_perm.mem_iff.mpr (List.mem_finRange v)
  have rank:=List.idxOf_lt_length_iff.mpr member
  simpa only [Array.length_toList,input.order.size_eq,input.graph.nWord_eq,Nat.zero_add] using rank

 theorem scanComponents_complete_size (input : RetainedMSTSelectionInput G T root capacity live)
    (count : ℕ) (same : count=input.graph.nWord) (state : ComponentState input)
    (target : Fin G.n→Fin G.n) (recurrence : ComponentRecurrence input state.source target) (v : Fin G.n) :
    (scanComponents input count 0 (by omega) state).val.labelValue v=target v :=by
  subst count
  exact scanComponents_complete input state target recurrence v

end SSSP.Local.RetainedOwnerResidual
