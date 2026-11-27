import SSSP.Routing.RetainedRoutingMergeColumns
import SSSP.Routing.RetainedRoutingPrefixWrite

/-! Erased word-prefix specification of the actual selected-row column. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingSelectedWords {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) : List ℕ :=
  state.selectedRow.cells.toList.take state.selectedCount

 theorem routingMergeStep_selectedWords {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (u v : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count) :
    routingSelectedWords (state.step u v weight band row).val=
      if (state.uf.unite u v).val.merged=true ∧state.selectedCount< state.nodeBase then
        routingSelectedWords state++[row.val] else routingSelectedWords state :=by
  cases merged : (state.uf.unite u v).val.merged with
  | false=>
    simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,Bool.false_eq_true,
      ↓reduceIte,Comp.pure_val,routingSelectedWords,RoutingMergeColumns.withUF,false_and]
    all_goals rfl
  | true=>
    by_cases room : state.selectedCount< state.nodeBase
    · have cap : state.selectedCount< r :=by simpa only [state.nodeBase_eq] using room
      have filled:=routingPrefixWrite state.selectedRow state.selectedOwned ⟨state.selectedCount,cap⟩ row.val
      simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
        Comp.wordLt_val,decide_eq_true_eq,room,true_and,routingSelectedWords]
      exact filled
    · simp only [RoutingMergeColumns.step,Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
        Comp.wordLt_val,decide_eq_true_eq,room,true_and,routingSelectedWords,Comp.pure_val,
        RoutingMergeColumns.withUF]

end SSSP.Routing
