import SSSP.Local.RetainedOwnerPivotPrefixRun
import SSSP.Local.RetainedOwnerPivotPrefixStepSemantics

/-! The initialized ID prefix contains exactly the inspected true pivot bits.
List/filter expressions below are erased specification views. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem collectPivotPrefix_spec (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining ≤ input.graph.nWord) (state : PivotPrefixState input)
      (budget : state.table.written+remaining ≤ G.n),
    (collectPivotPrefix input remaining bound state budget).val.source=state.source ∧
    (collectPivotPrefix input remaining bound state budget).val.contents=state.contents++
      (((List.finRange G.n).take remaining).reverse.filter fun v=>state.source.values.markedValue v) :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state budget
      rw [collectPivotPrefix]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,
        List.take_zero,List.reverse_nil,List.filter_nil,List.append_nil,and_self]
  | succ remaining ih=>
      intro bound state budget
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let position : Fin G.n:=⟨remaining,indexBound⟩
      have room : state.table.written<G.n :=by omega
      let next:=(collectPivotAt input state position room).val
      have growth:=collectPivotAt_written input state position room
      have nextBudget : next.table.written+remaining ≤ G.n :=by
        change (collectPivotAt input state position room).val.table.written+remaining ≤ G.n
        omega
      have tail:=ih (by omega) next nextBudget
      have sourceEq : next.source=state.source:=collectPivotAt_source input state position room
      have contentsEq : next.contents=state.contents++(if state.source.values.markedValue position then [position] else []):=
        collectPivotAt_contents input state position room
      rw [collectPivotPrefix]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (collectPivotPrefix input remaining (by omega) next nextBudget).val.source=state.source ∧_
      constructor
      · exact tail.1.trans sourceEq
      · rw [tail.2,sourceEq,contentsEq]
        rw [List.take_succ_eq_append_getElem (by simpa only [List.length_finRange] using indexBound),List.reverse_append]
        simp only [List.reverse_singleton,List.singleton_append,List.filter_cons,List.getElem_finRange]
        change (state.contents++(if state.source.values.markedValue position then [position] else []))++
          (((List.finRange G.n).take remaining).reverse.filter fun v=>state.source.values.markedValue v)=
          state.contents++(if state.source.values.markedValue position then position::
            (((List.finRange G.n).take remaining).reverse.filter fun v=>state.source.values.markedValue v)
            else (((List.finRange G.n).take remaining).reverse.filter fun v=>state.source.values.markedValue v))
        cases marked : state.source.values.markedValue position <;>
          simp only [marked,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.singleton_append,List.nil_append,List.append_nil]

end SSSP.Local.RetainedOwnerResidual
