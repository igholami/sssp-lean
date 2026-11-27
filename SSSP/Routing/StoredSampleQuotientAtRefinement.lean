import SSSP.Routing.StoredSampleQuotientAt

/-! Erased proof views package the dependent ID count before comparing graphs.
The executed quotient remains the retained-record constructor; these views are
used only in propositions about its fields and operation trace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private structure QuotientProblem (G : PivotGraph) where
  S : SampleGraph G.t
  anchor : ℝ
  positive : 0<anchor
  uf : SmallLargeUF G.t
  connectivity : ∀x y,uf.comp x=uf.comp y ↔ SubReachable (S.E.filter fun e =>S.w e<anchor/(TParam G.t : ℝ)^2) x y
  records : List (SampledEdgeRecord G)
  weights : ∀r∈records,r.weight=S.w s(r.source,r.target)
  nodup : ((records.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).Nodup
  window : ∀e : Sym2 (Fin G.t),(∃p∈records.map (fun r =>(r.source,r.target)),s(p.1,p.2)=e) ↔
    e∈S.E ∧ anchor/(TParam G.t : ℝ)^2≤S.w e ∧ S.w e≤(TParam G.t : ℝ)^2*anchor

private abbrev IdCertificate {G : PivotGraph} (C : QuotientProblem G) :=
  {result : (Fin G.t→Option ℕ)×ℕ // QuotientLocalIdInv result.1 result.2 ∧
    (∀p∈C.records.map (fun r =>(r.source,r.target)),C.uf.comp p.1≠C.uf.comp p.2 →
      (result.1 (C.uf.comp p.1)).isSome ∧ (result.1 (C.uf.comp p.2)).isSome) ∧
    result.2≤2*((C.records.map (fun r =>(r.source,r.target))).filter fun p =>decide (C.uf.comp p.1≠C.uf.comp p.2)).length}

private noncomputable def paperIds {G : PivotGraph} (C : QuotientProblem G) : IdCertificate C := by
  let run := assignQuotientLocalIdsReference C.uf.comp (C.records.map fun r =>(r.source,r.target)) (fun _ =>none) 0
  have h := assignQuotientLocalIdsReference_spec C.uf.comp (C.records.map fun r =>(r.source,r.target))
    (fun _ =>none) 0 (quotientLocalIdInv_empty G.t)
  exact ⟨run.val,h.1,h.2.2.1,by simpa only [zero_add] using h.2.2.2.1⟩

private noncomputable def retainedIds {G : PivotGraph} (C : QuotientProblem G) : IdCertificate C := by
  let run := assignStoredQuotientLocalIds G C.uf.comp C.records (fun _ =>none) 0
  have h := (paperIds C).property
  have eq := assignStoredQuotientLocalIds_reference G C.uf.comp C.records (fun _ =>none) 0
  change run.val=(paperIds C).val at eq
  rw [←eq] at h
  exact ⟨run.val,h⟩

private theorem retainedIds_eq {G : PivotGraph} (C : QuotientProblem G) : retainedIds C=paperIds C :=
  Subtype.ext (assignStoredQuotientLocalIds_reference G C.uf.comp C.records (fun _ =>none) 0)

private noncomputable def retainedMap {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  mapStoredQuotientEdges G C.uf.comp ids.val.1 (quotientLocalIdInv_lt_next ids.property.1) C.records
private noncomputable def paperMap {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  mapQuotientEdgesReference C.S.w C.uf.comp ids.val.1 (quotientLocalIdInv_lt_next ids.property.1)
    (C.records.map fun r =>(r.source,r.target))
private theorem map_values {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    (retainedMap C ids).val=(paperMap C ids).val :=
  mapStoredQuotientEdges_reference G C.uf.comp ids.val.1 (quotientLocalIdInv_lt_next ids.property.1) C.S.w C.records C.weights

private theorem paperRows_nonnegative {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    ∀e∈(paperMap C ids).val,0≤e.2.2 := by
  have h := mapQuotientEdgesReference_spec C.S.w C.uf.comp ids.val.1
    (quotientLocalIdInv_lt_next ids.property.1) (C.records.map fun r =>(r.source,r.target)) ids.property.2.1
  intro row member
  obtain ⟨p,hp,_,_,_,hw⟩ := h.2.2.1 row member
  rw [hw]
  exact C.S.w_nonneg ((C.window s(p.1,p.2)).mp ⟨p,hp,rfl⟩).1
private theorem retainedRows_nonnegative {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    ∀e∈(retainedMap C ids).val,0≤e.2.2 := by
  rw [map_values]
  exact paperRows_nonnegative C ids

private noncomputable def retainedGraph {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  buildStoredQuotientGraph ids.val.2 (retainedMap C ids).val (retainedRows_nonnegative C ids)
private noncomputable def paperGraph {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  buildMultigraphFromEdges ids.val.2 (paperMap C ids).val (paperRows_nonnegative C ids)

private theorem edgeGraph_congr (v : ℕ) (xs ys : List (Fin v×Fin v×ℝ))
    (hxs : ∀e∈xs,0≤e.2.2) (hys : ∀e∈ys,0≤e.2.2) (eq : xs=ys) :
    buildMultigraphFromEdges v xs hxs=buildMultigraphFromEdges v ys hys := by
  cases eq
  rfl

private theorem graph_values {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    (retainedGraph C ids).val=(paperGraph C ids).val := by
  unfold retainedGraph paperGraph
  rw [buildStoredQuotientGraph_val]
  exact congrArg Comp.val (edgeGraph_congr _ _ _ _ _ (map_values C ids))

private structure QuotientSnapshot (t : ℕ) where
  Q : Multigraph
  compMap : Fin t→Option (Fin Q.n)
private def snapshot {t : ℕ} {S : SampleGraph t} {a : ℝ} (data : QuotientData S a) : QuotientSnapshot t :=
  ⟨data.Q,data.compMap⟩
private theorem quotientData_eq_of_snapshot {t : ℕ} {S : SampleGraph t} {a : ℝ}
    (left right : QuotientData S a) (eq : snapshot left=snapshot right) : left=right := by
  cases left
  cases right
  cases eq
  rfl

private def snapshotWithIds {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C)
    (Q : Multigraph) (size : Q.n=ids.val.2) : QuotientSnapshot G.t :=
  ⟨Q,fun x =>(ids.val.1 (C.uf.comp x)).attach.map fun ⟨k,hk⟩ =>
    ⟨k,size.symm ▸ quotientLocalIdInv_lt_next ids.property.1 _ k hk⟩⟩
private theorem snapshot_graph_congr {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C)
    (Q R : Multigraph) (eq : Q=R) (hQ : Q.n=ids.val.2) (hR : R.n=ids.val.2) :
    snapshotWithIds C ids Q hQ=snapshotWithIds C ids R hR := by
  cases eq
  rfl
private noncomputable def retainedSnapshot {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  snapshotWithIds C ids (retainedGraph C ids).val rfl
private noncomputable def paperSnapshot {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :=
  snapshotWithIds C ids (paperGraph C ids).val rfl
private theorem snapshot_values {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    retainedSnapshot C ids=paperSnapshot C ids :=
  snapshot_graph_congr C ids _ _ (graph_values C ids) rfl rfl

private noncomputable def retainedWork {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) : ℕ :=
  (retainedMap C ids).cost+(retainedGraph C ids).cost
private noncomputable def paperWork {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) : ℕ :=
  (paperMap C ids).cost+(paperGraph C ids).cost
private theorem work_bound {G : PivotGraph} (C : QuotientProblem G) (ids : IdCertificate C) :
    retainedWork C ids≤4*paperWork C ids := by
  have hm := mapStoredQuotientEdges_cost G C.uf.comp ids.val.1 (quotientLocalIdInv_lt_next ids.property.1) C.S.w C.records C.weights
  change (retainedMap C ids).cost≤4*(paperMap C ids).cost at hm
  have hg := buildStoredQuotientGraph_cost_reference ids.val.2 (retainedMap C ids).val (retainedRows_nonnegative C ids)
  change (retainedGraph C ids).cost≤4*(buildMultigraphFromEdges ids.val.2 (retainedMap C ids).val _).cost at hg
  have hc : (buildMultigraphFromEdges ids.val.2 (retainedMap C ids).val (retainedRows_nonnegative C ids)).cost=
      (paperGraph C ids).cost := by
    exact congrArg Comp.cost (edgeGraph_congr _ _ _ _ _ (map_values C ids))
  rw [hc] at hg
  unfold retainedWork paperWork
  omega

variable (G : PivotGraph) (S : SampleGraph G.t) (a : ℝ) (ha : 0<a)
    (uf : SmallLargeUF G.t)
    (huf : ∀x y,uf.comp x=uf.comp y ↔ SubReachable (S.E.filter fun e =>S.w e<a/(TParam G.t : ℝ)^2) x y)
    (records : List (SampledEdgeRecord G))
    (weights : ∀record∈records,record.weight=S.w s(record.source,record.target))
    (nodup : ((records.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).Nodup)
    (window : ∀e : Sym2 (Fin G.t),(∃p∈records.map (fun r =>(r.source,r.target)),s(p.1,p.2)=e) ↔
      e∈S.E ∧ a/(TParam G.t : ℝ)^2≤S.w e ∧ S.w e≤(TParam G.t : ℝ)^2*a)

 theorem buildStoredSampleQuotientAt_val :
    (buildStoredSampleQuotientAt G S a ha uf huf records weights nodup window).val=
      (buildQuotientAt S a ha uf huf (records.map fun r =>(r.source,r.target)) nodup window).val := by
  let C : QuotientProblem G := ⟨S,a,ha,uf,huf,records,weights,nodup,window⟩
  apply quotientData_eq_of_snapshot
  calc
    _ = retainedSnapshot C (retainedIds C) := by rfl
    _ = paperSnapshot C (retainedIds C) := snapshot_values C _
    _ = paperSnapshot C (paperIds C) := congrArg (paperSnapshot C) (retainedIds_eq C)
    _ = _ := by rfl

 theorem buildStoredSampleQuotientAt_cost_reference :
    (buildStoredSampleQuotientAt G S a ha uf huf records weights nodup window).cost≤
      4*(buildQuotientAt S a ha uf huf (records.map fun r =>(r.source,r.target)) nodup window).cost := by
  let C : QuotientProblem G := ⟨S,a,ha,uf,huf,records,weights,nodup,window⟩
  have hi := assignStoredQuotientLocalIds_cost G uf.comp records (fun _ =>none) 0
  have hw := work_bound C (retainedIds C)
  conv at hw => rhs; rw [retainedIds_eq C]
  have actualCost : (buildStoredSampleQuotientAt G S a ha uf huf records weights nodup window).cost=
      (assignStoredQuotientLocalIds G uf.comp records (fun _ =>none) 0).cost+retainedWork C (retainedIds C) := by
    simp only [buildStoredSampleQuotientAt,Comp.bind_cost',Comp.pure_cost,add_zero,Nat.add_assoc,id]
    rfl
  have referenceCost : (buildQuotientAt S a ha uf huf (records.map fun r =>(r.source,r.target)) nodup window).cost=
      (assignQuotientLocalIdsReference uf.comp (records.map fun r =>(r.source,r.target)) (fun _ =>none) 0).cost+
        paperWork C (paperIds C) := by
    simp only [buildQuotientAt,Comp.bind_cost',Comp.pure_cost,add_zero,Nat.add_assoc]
    rfl
  rw [actualCost,referenceCost]
  omega
end SSSP.Routing
