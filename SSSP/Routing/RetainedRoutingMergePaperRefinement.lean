import SSSP.Routing.RetainedRoutingMergePassRefinement

/-! Erased compatibility with the paper Kruskal loop. Runtime reads and writes
remain those of the retained column implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingKruskalRows {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count) : List (ℕ×Fin r×Fin r) :=
  match fuel with
  | 0=>[]
  | k+1=>
    let event:=(readEvent ⟨cursor,by omega⟩).val
    (event.band,event.source,event.target)::routingKruskalRows readEvent k (cursor+1) (by omega)

 theorem kruskalLoop_cons_value {r : ℕ} (w : Sym2 (Fin r)→ℝ) (reference : KruskalState r)
    (event : RoutingMergeEvent r) (rest : List (ℕ×Fin r×Fin r))
    (weight : event.weight=w s(event.source,event.target)) :
    (kruskalLoop w reference ((event.band,event.source,event.target)::rest)).val=
      (kruskalLoop w (routingKruskalStep reference event) rest).val :=by
  rw [kruskalLoop]
  simp only [Comp.bind_val',Comp.emitN_val]
  unfold routingKruskalStep
  dsimp only
  split_ifs
  all_goals simp only [routingKruskalMerged,weight,Comp.bind_val',Comp.emitN_val]

 theorem routingKruskalPass_paper {r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (w : Sym2 (Fin r)→ℝ) (weights : ∀i,(readEvent i).val.weight=w s((readEvent i).val.source,(readEvent i).val.target))
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count) (reference : KruskalState r) :
    routingKruskalPassReference readEvent fuel cursor bounds reference=
      (kruskalLoop w reference (routingKruskalRows readEvent fuel cursor bounds)).val :=by
  induction fuel generalizing cursor reference with
  | zero=>rfl
  | succ fuel ih=>
    rw [routingKruskalPassReference,routingKruskalRows,kruskalLoop_cons_value _ _ _ _ (weights _)]
    exact ih (cursor+1) _ _

end SSSP.Routing
