import SSSP.Routing.RetainedRoutingSelectedWords
import SSSP.Routing.RetainedRoutingMergePass

/-! Erased decoding of the selected-row prefix. Executed consumers read the
word column with its proven initialized-prefix and source-index bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingDecodeSelectedRow {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (row : ℕ) : Option (Fin r×Fin r) :=
  if bounded : row< count then
    let event:=(readEvent ⟨row,bounded⟩).val
    some (event.source,event.target)
  else none

 def routingSelectedPairs {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r)) (state : RoutingMergeColumns capacity r live) :
    List (Fin r×Fin r) :=(routingSelectedWords state).filterMap (routingDecodeSelectedRow readEvent)

 theorem routingDecodeSelectedRow_at {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (row : Fin count) : routingDecodeSelectedRow readEvent row.val=
      some ((readEvent row).val.source,(readEvent row).val.target) :=by
  simp only [routingDecodeSelectedRow,row.isLt,↓reduceDIte]

 theorem routingDecodeSelectedRows_length {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (rows : List ℕ) (bounded : ∀row∈rows,row< count) :
    (rows.filterMap (routingDecodeSelectedRow readEvent)).length=rows.length :=by
  induction rows with
  | nil=> rfl
  | cons row rest ih=>
    have head:=bounded row (by simp)
    have tail : ∀i∈rest,i< count :=fun i hi=> bounded i (List.mem_cons_of_mem _ hi)
    simp only [List.filterMap_cons,routingDecodeSelectedRow,head,↓reduceDIte,List.length_cons]
    exact congrArg Nat.succ (ih tail)

 theorem routingMergeStep_selected_bound {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (u v : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count)
    (bounded : ∀i∈routingSelectedWords state,i< count) :
    ∀i∈routingSelectedWords (state.step u v weight band row).val,i< count :=by
  rw [routingMergeStep_selectedWords]
  split_ifs
  · intro i member
    rcases List.mem_append.mp member with old|last
    · exact bounded i old
    · have same : i=row.val :=by simpa only [List.mem_singleton] using last
      simpa only [same] using row.isLt
  · exact bounded

 theorem routingMergeStep_selected_pairs {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (state : RoutingMergeColumns capacity r live) (row : Fin count) :
    routingSelectedPairs readEvent (state.step (readEvent row).val.source (readEvent row).val.target
      (readEvent row).val.weight (readEvent row).val.band row).val=
      if (state.uf.unite (readEvent row).val.source (readEvent row).val.target).val.merged=true ∧state.selectedCount< state.nodeBase then
        routingSelectedPairs readEvent state++[((readEvent row).val.source,(readEvent row).val.target)]
      else routingSelectedPairs readEvent state :=by
  unfold routingSelectedPairs
  rw [routingMergeStep_selectedWords]
  split_ifs
  · rw [List.filterMap_append]
    simp only [List.filterMap_cons,List.filterMap_nil,routingDecodeSelectedRow_at]
  · rfl

end SSSP.Routing
