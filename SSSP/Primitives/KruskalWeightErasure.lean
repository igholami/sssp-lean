import SSSP.Primitives.KruskalMergeQueries

/-! Kruskal reconstruction copies event weights but never branches on them.
Changing only those weights preserves the actual union-find state, component
node pointers, parent array, and operation trace. This permits proof-only
integer-class reference weights without a runtime word-to-real conversion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def KruskalMergeState.shape {n k : ℕ} (state : KruskalMergeState n k) :=
  (state.components,state.componentNode,state.parent)

 theorem kruskalMergeStep_shape {n k : ℕ} (a b : KruskalMergeState n k)
    (hshape : a.shape = b.shape) (x y : Fin n) (fresh : Fin k) (w z : ℝ) :
    (kruskalMergeStep a x y fresh w).val.shape =
      (kruskalMergeStep b x y fresh z).val.shape := by
  rcases a with ⟨ca,na,pa,ha⟩
  rcases b with ⟨cb,nb,pb,hb⟩
  simp only [KruskalMergeState.shape,Prod.mk.injEq] at hshape
  rcases hshape with ⟨rfl,rfl,rfl⟩
  simp only [kruskalMergeStep_val]
  split_ifs <;> rfl

 theorem kruskalMergeStep_trace_reweight {n k : ℕ} (a b : KruskalMergeState n k)
    (hshape : a.shape = b.shape) (x y : Fin n) (fresh : Fin k) (w z : ℝ) :
    (kruskalMergeStep a x y fresh w).trace =
      (kruskalMergeStep b x y fresh z).trace := by
  rcases a with ⟨ca,na,pa,ha⟩
  rcases b with ⟨cb,nb,pb,hb⟩
  simp only [KruskalMergeState.shape,Prod.mk.injEq] at hshape
  rcases hshape with ⟨rfl,rfl,rfl⟩
  unfold kruskalMergeStep
  simp only [Comp.bind_trace',Comp.bind_val',Comp.emit_val]
  split_ifs <;> rfl

 def KruskalMergeEvent.reweight {n k : ℕ} (weight : KruskalMergeEvent n k → ℝ)
    (event : KruskalMergeEvent n k) : KruskalMergeEvent n k :=
  {event with weight := weight event}

 theorem kruskalMergeLoop_reweight_shape {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (weight : KruskalMergeEvent n k → ℝ) (a b : KruskalMergeState n k)
    (hshape : a.shape = b.shape) :
    (kruskalMergeLoop events a).val.shape =
      (kruskalMergeLoop (events.map (KruskalMergeEvent.reweight weight)) b).val.shape := by
  induction events generalizing a b with
  | nil => exact hshape
  | cons e rest ih =>
      simp only [kruskalMergeLoop,List.map_cons,Comp.bind_val',KruskalMergeEvent.reweight]
      exact ih _ _ (kruskalMergeStep_shape a b hshape e.src e.dst e.node e.weight (weight e))

 theorem kruskalMergeLoop_reweight_trace {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (weight : KruskalMergeEvent n k → ℝ) (a b : KruskalMergeState n k)
    (hshape : a.shape = b.shape) :
    (kruskalMergeLoop events a).trace =
      (kruskalMergeLoop (events.map (KruskalMergeEvent.reweight weight)) b).trace := by
  induction events generalizing a b with
  | nil => rfl
  | cons e rest ih =>
      simp only [kruskalMergeLoop,List.map_cons,Comp.bind_trace',KruskalMergeEvent.reweight]
      rw [kruskalMergeStep_trace_reweight a b hshape e.src e.dst e.node e.weight (weight e)]
      congr 1
      exact ih _ _ (kruskalMergeStep_shape a b hshape e.src e.dst e.node e.weight (weight e))

 theorem buildKruskalMerges_reweight_shape {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ) :
    (buildKruskalMerges leaf events).val.shape =
      (buildKruskalMerges leaf (events.map (KruskalMergeEvent.reweight weight))).val.shape :=
  kruskalMergeLoop_reweight_shape events weight _ _ rfl

 theorem buildKruskalMerges_reweight_parent {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ) :
    (buildKruskalMerges leaf events).val.parent =
      (buildKruskalMerges leaf (events.map (KruskalMergeEvent.reweight weight))).val.parent :=
  congrArg (fun shape => shape.2.2) (buildKruskalMerges_reweight_shape leaf events weight)

 theorem buildKruskalMerges_reweight_trace {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ) :
    (buildKruskalMerges leaf events).trace =
      (buildKruskalMerges leaf (events.map (KruskalMergeEvent.reweight weight))).trace := by
  simp only [buildKruskalMerges,Comp.bind_trace']
  rw [kruskalMergeLoop_reweight_trace events weight _ _ rfl]

 theorem buildKruskalMerges_reweight_cost {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ) :
    (buildKruskalMerges leaf events).cost =
      (buildKruskalMerges leaf (events.map (KruskalMergeEvent.reweight weight))).cost :=
  congrArg List.length (buildKruskalMerges_reweight_trace leaf events weight)

 theorem reweighted_events_node_order {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (weight : KruskalMergeEvent n k → ℝ)
    (h : events.Pairwise fun a b => a.node.val < b.node.val) :
    (events.map (KruskalMergeEvent.reweight weight)).Pairwise fun a b => a.node.val < b.node.val := by
  simpa only [List.pairwise_map,KruskalMergeEvent.reweight] using h

 theorem reweighted_events_after_leaves {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ)
    (h : ∀e ∈ events,∀v,(leaf v).val < e.node.val) :
    ∀e ∈ events.map (KruskalMergeEvent.reweight weight),∀v,(leaf v).val < e.node.val := by
  intro e he v
  obtain ⟨original,hm,rfl⟩ := List.mem_map.mp he
  exact h original hm v

 theorem buildKruskalMergeIndex_reweight_parent {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (weight : KruskalMergeEvent n k → ℝ)
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀e ∈ events,∀v,(leaf v).val < e.node.val) :
    (buildKruskalMergeIndex leaf events horder hf).val.forest.parent =
      (buildKruskalMergeIndex leaf (events.map (KruskalMergeEvent.reweight weight))
        (reweighted_events_node_order events weight horder)
        (reweighted_events_after_leaves leaf events weight hf)).val.forest.parent := by
  rw [buildKruskalMergeIndex_parent,buildKruskalMergeIndex_parent]
  exact buildKruskalMerges_reweight_parent leaf events weight

end SSSP.Primitives
