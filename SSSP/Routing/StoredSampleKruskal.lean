import SSSP.Routing.StoredSampleBandScan

/-! Kruskal consumes retained sampled weights and retains the selected records.
The pair-key weight function occurs only in the refinement theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def storedSampleKruskal (G : PivotGraph) :
    KruskalState G.t → List (SampledEdgeRecord G) →
      List (ℕ × SampledEdgeRecord G) → Comp (KruskalState G.t × List (SampledEdgeRecord G))
  | state,selected,[] =>Comp.pure (state,selected)
  | state,selected,(band,record)::rest =>
    Comp.bind (Comp.emitN .arrayRead 3 (record.source,record.target,record.weight)) fun fields =>
    Comp.bind (slUnion state.uf fields.1 fields.2.1) fun result =>
      if result.1 then
        let comparison := Comp.emit .wordCmp (decide (state.nextNode<2*G.t))
        let branch := if capacity : comparison.val=true then
          have limit : state.nextNode<2*G.t := of_decide_eq_true capacity
          let node : Fin (2*G.t) := ⟨state.nextNode,limit⟩
          let winner := result.2.1
          let loser := result.2.2.1
          Comp.bind (Comp.emitN .arrayRead 2 (state.compRoot winner,state.compRoot loser)) fun roots =>
          Comp.bind (Comp.emitN .arrayWrite 6 ({
            uf := result.2.2.2
            compRoot := Function.update state.compRoot winner node
            parent := Function.update (Function.update state.parent roots.1 (some node)) roots.2 (some node)
            mergeWeight := Function.update state.mergeWeight node fields.2.2
            mergeBand := Function.update state.mergeBand node band
            nextNode := state.nextNode+1
            forestRev := (fields.1,fields.2.1)::state.forestRev } : KruskalState G.t)) fun next =>
          Comp.bind (Comp.emit .arrayWrite (record::selected)) fun selected' =>
            storedSampleKruskal G next selected' rest
        else storedSampleKruskal G {state with uf:=result.2.2.2} selected rest
        ⟨branch.val,comparison.trace++branch.trace⟩
      else storedSampleKruskal G state selected rest

 theorem storedSampleKruskal_reference (G : PivotGraph) (weight : Sym2 (Fin G.t) → ℝ)
    (records : List (ℕ × SampledEdgeRecord G)) (state : KruskalState G.t)
    (selected : List (SampledEdgeRecord G))
    (correct : ∀item∈records,item.2.weight=weight s(item.2.source,item.2.target)) :
    (storedSampleKruskal G state selected records).val.1=
      (kruskalLoop weight state (records.map fun item =>(item.1,item.2.source,item.2.target))).val := by
  induction records generalizing state selected with
  | nil =>rfl
  | cons item rest ih =>
    rcases item with ⟨band,record⟩
    have hw : record.weight=weight s(record.source,record.target) :=
      correct (band,record) (by simp)
    have hr : ∀item∈rest,item.2.weight=weight s(item.2.source,item.2.target) :=
      fun item h =>correct item (List.mem_cons_of_mem _ h)
    simp only [storedSampleKruskal,kruskalLoop,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
      decide_eq_true_eq,List.map_cons]
    split_ifs
    all_goals try simp only [Comp.bind_val',Comp.emitN_val,Comp.emit_val,hw]
    all_goals exact ih _ _ hr

 theorem storedSampleKruskal_selected (G : PivotGraph)
    (records : List (ℕ × SampledEdgeRecord G)) (state : KruskalState G.t)
    (selected : List (SampledEdgeRecord G))
    (same : selected.map (fun e =>(e.source,e.target))=state.forestRev) :
    ((storedSampleKruskal G state selected records).val.2.map fun e =>(e.source,e.target))=
      (storedSampleKruskal G state selected records).val.1.forestRev := by
  induction records generalizing state selected with
  | nil =>exact same
  | cons item rest ih =>
    rcases item with ⟨band,record⟩
    simp only [storedSampleKruskal,Comp.bind_val',Comp.emitN_val,Comp.emit_val,decide_eq_true_eq]
    split_ifs
    all_goals try simp only [Comp.bind_val',Comp.emitN_val,Comp.emit_val]
    all_goals apply ih
    all_goals simp only [List.map_cons,same]

 theorem storedSampleKruskal_all (G : PivotGraph)
    (records : List (ℕ × SampledEdgeRecord G)) (state : KruskalState G.t)
    (selected : List (SampledEdgeRecord G)) (predicate : SampledEdgeRecord G → Prop)
    (initial : ∀record∈selected,predicate record)
    (events : ∀item∈records,predicate item.2) :
    ∀record∈(storedSampleKruskal G state selected records).val.2,predicate record := by
  induction records generalizing state selected with
  | nil =>exact initial
  | cons item rest ih =>
    rcases item with ⟨band,record⟩
    have head : predicate record := events (band,record) (by simp)
    have tail : ∀item∈rest,predicate item.2 := fun item h =>events item (List.mem_cons_of_mem _ h)
    simp only [storedSampleKruskal,Comp.bind_val',Comp.emitN_val,Comp.emit_val,decide_eq_true_eq]
    split_ifs
    all_goals try simp only [Comp.bind_val',Comp.emitN_val,Comp.emit_val]
    all_goals apply ih
    all_goals first | exact tail | exact initial | simpa only [List.mem_cons,forall_eq_or_imp] using And.intro head initial

private theorem storedKruskalComparison_cost {α : Type} (test : Bool) (run : Comp α) :
    (⟨run.val,(Comp.emit .wordCmp test).trace++run.trace⟩ : Comp α).cost=1+run.cost := by
  simp [Comp.cost,Comp.emit,Nat.add_comm]

 theorem storedSampleKruskal_cost (G : PivotGraph) (weight : Sym2 (Fin G.t) → ℝ)
    (records : List (ℕ × SampledEdgeRecord G)) (state : KruskalState G.t)
    (selected : List (SampledEdgeRecord G))
    (correct : ∀item∈records,item.2.weight=weight s(item.2.source,item.2.target)) :
    (storedSampleKruskal G state selected records).cost≤
      (kruskalLoop weight state (records.map fun item =>(item.1,item.2.source,item.2.target))).cost+
        8*records.length := by
  induction records generalizing state selected with
  | nil =>simp [storedSampleKruskal,kruskalLoop]
  | cons item rest ih =>
    rcases item with ⟨band,record⟩
    have hw : record.weight=weight s(record.source,record.target) := correct (band,record) (by simp)
    have hr : ∀item∈rest,item.2.weight=weight s(item.2.source,item.2.target) :=
      fun item h =>correct item (List.mem_cons_of_mem _ h)
    have children : ∀next previous,
        (storedSampleKruskal G next previous rest).cost≤
          (kruskalLoop weight next (rest.map fun item =>(item.1,item.2.source,item.2.target))).cost+
            8*rest.length := fun next previous =>ih next previous hr
    simp only [storedSampleKruskal,kruskalLoop,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
      Comp.emit_val,decide_eq_true_eq,List.map_cons,storedKruskalComparison_cost]
    split_ifs
    all_goals try simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,Comp.emit_cost,Comp.emit_val,
      storedKruskalComparison_cost,hw,List.length_cons,Nat.mul_succ]
    all_goals grind only [children]

end SSSP.Routing
