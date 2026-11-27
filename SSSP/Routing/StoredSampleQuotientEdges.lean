import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.BandQuotients

/-! Quotient local IDs and weighted edge rows are built directly from retained
sample records. The pair-list routines occur only in erased refinement and
cost proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def retainQuotientId {t : ℕ} (ids : Fin t→Option ℕ) (next : ℕ) (vertex : Fin t) :
    Comp ((Fin t→Option ℕ)×ℕ) :=
  Comp.bind (Comp.emit .arrayRead (ids vertex)) fun current =>
    match current with
    | some _ =>Comp.pure (ids,next)
    | none =>Comp.bind (Comp.emit .wordAdd (next+1)) fun next' =>
        Comp.emit .arrayWrite (Function.update ids vertex (some next),next')

 theorem retainQuotientId_val {t : ℕ} (ids : Fin t→Option ℕ) (next : ℕ) (vertex : Fin t) :
    (retainQuotientId ids next vertex).val=
      match ids vertex with
      | some _ =>(ids,next)
      | none =>(Function.update ids vertex (some next),next+1) := by
  unfold retainQuotientId
  simp only [Comp.bind_val',Comp.emit_val]
  split <;> rfl

 theorem retainQuotientId_cost {t : ℕ} (ids : Fin t→Option ℕ) (next : ℕ) (vertex : Fin t) :
    (retainQuotientId ids next vertex).cost≤3 := by
  unfold retainQuotientId
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  split <;> simp only [Comp.pure_cost,Comp.bind_cost',Comp.emit_cost] <;> omega

noncomputable def assignStoredQuotientLocalIds (G : PivotGraph) (comp : Fin G.t→Fin G.t) :
    List (SampledEdgeRecord G) → (Fin G.t→Option ℕ) → ℕ → Comp ((Fin G.t→Option ℕ)×ℕ)
  | [],ids,next =>Comp.pure (ids,next)
  | record::rest,ids,next =>
    Comp.bind (Comp.emitN .arrayRead 2 (record.source,record.target)) fun endpoints =>
    Comp.bind (Comp.emitN .arrayRead 2 (comp endpoints.1,comp endpoints.2)) fun components =>
    Comp.bind (Comp.emit .wordCmp (decide (components.1=components.2))) fun same =>
      if same then assignStoredQuotientLocalIds G comp rest ids next else
      Comp.bind (retainQuotientId ids next components.1) fun first =>
      Comp.bind (retainQuotientId first.1 first.2 components.2) fun second =>
        assignStoredQuotientLocalIds G comp rest second.1 second.2

 theorem assignStoredQuotientLocalIds_reference (G : PivotGraph) (comp : Fin G.t→Fin G.t)
    (records : List (SampledEdgeRecord G)) (ids : Fin G.t→Option ℕ) (next : ℕ) :
    (assignStoredQuotientLocalIds G comp records ids next).val=
      (assignQuotientLocalIdsReference comp (records.map fun r =>(r.source,r.target)) ids next).val := by
  induction records generalizing ids next with
  | nil =>rfl
  | cons record rest ih =>
    simp only [assignStoredQuotientLocalIds,assignQuotientLocalIdsReference_cons,List.map_cons,
      Comp.bind_val',Comp.emitN_val,Comp.emit_val,decide_eq_true_eq]
    split_ifs
    · exact ih _ _
    · simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,retainQuotientId_val,ih] <;> rfl

 theorem assignStoredQuotientLocalIds_cost (G : PivotGraph) (comp : Fin G.t→Fin G.t)
    (records : List (SampledEdgeRecord G)) (ids : Fin G.t→Option ℕ) (next : ℕ) :
    (assignStoredQuotientLocalIds G comp records ids next).cost≤
      4*(assignQuotientLocalIdsReference comp (records.map fun r =>(r.source,r.target)) ids next).cost := by
  induction records generalizing ids next with
  | nil =>simp [assignStoredQuotientLocalIds,assignQuotientLocalIdsReference_nil]
  | cons record rest ih =>
    simp only [assignStoredQuotientLocalIds,assignQuotientLocalIdsReference_cons,List.map_cons,
      Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.emitN_val,Comp.emit_val,decide_eq_true_eq]
    split_ifs with hequal
    · have h := ih ids next
      omega
    · have h1 := retainQuotientId_cost ids next (comp record.source)
      have h2 := retainQuotientId_cost (retainQuotientId ids next (comp record.source)).val.1
        (retainQuotientId ids next (comp record.source)).val.2 (comp record.target)
      have h := ih
        (retainQuotientId (retainQuotientId ids next (comp record.source)).val.1
          (retainQuotientId ids next (comp record.source)).val.2 (comp record.target)).val.1
        (retainQuotientId (retainQuotientId ids next (comp record.source)).val.1
          (retainQuotientId ids next (comp record.source)).val.2 (comp record.target)).val.2
      simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val,Comp.emitN_val]
      have htarget : comp record.target≠comp record.source := Ne.symm hequal
      cases hx : ids (comp record.source) <;> cases hy : ids (comp record.target) <;>
        simp only [retainQuotientId_val,hx,hy,Function.update_of_ne htarget,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.emit_val,Comp.emitN_val] at h1 h2 h ⊢ <;> omega

noncomputable def mapStoredQuotientEdges (G : PivotGraph) {v : ℕ}
    (comp : Fin G.t→Fin G.t) (ids : Fin G.t→Option ℕ) (hv : ∀c k,ids c=some k→k<v) :
    List (SampledEdgeRecord G) → Comp (List (Fin v×Fin v×ℝ))
  | [] =>Comp.pure []
  | record::rest =>
    Comp.bind (Comp.emitN .arrayRead 3 (record.source,record.target,record.weight)) fun fields =>
    Comp.bind (Comp.emitN .arrayRead 2 (comp fields.1,comp fields.2.1)) fun components =>
    Comp.bind (Comp.emit .wordCmp (decide (components.1=components.2))) fun same =>
      if same then mapStoredQuotientEdges G comp ids hv rest else
      let left := Comp.emit .arrayRead (ids components.1)
      let right := Comp.emit .arrayRead (ids components.2)
      Comp.bind left fun _ =>
      Comp.bind right fun _ =>
        match h1 : left.val,h2 : right.val with
        | some k1,some k2 =>
          Comp.bind (mapStoredQuotientEdges G comp ids hv rest) fun tail =>
            Comp.emit .arrayWrite
              ((⟨k1,hv components.1 k1 h1⟩,
                ⟨k2,hv components.2 k2 h2⟩,fields.2.2)::tail)
        | _,_ =>mapStoredQuotientEdges G comp ids hv rest

 theorem mapStoredQuotientEdges_reference (G : PivotGraph) {v : ℕ}
    (comp : Fin G.t→Fin G.t) (ids : Fin G.t→Option ℕ) (hv : ∀c k,ids c=some k→k<v)
    (weight : Sym2 (Fin G.t)→ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (mapStoredQuotientEdges G comp ids hv records).val=
      (mapQuotientEdgesReference weight comp ids hv (records.map fun r =>(r.source,r.target))).val := by
  induction records with
  | nil =>rfl
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [mapStoredQuotientEdges,mapQuotientEdgesReference_cons,List.map_cons,
      Comp.bind_val',Comp.emit_val,Comp.emitN_val,decide_eq_true_eq]
    split_ifs
    · exact ih hr
    · simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val]
      split
      · rename_i k1 k2 hs ht
        split
        · rename_i l1 l2 hleft hright
          have hl : k1=l1 := Option.some.inj (hs.symm.trans hleft)
          have hr' : k2=l2 := Option.some.inj (ht.symm.trans hright)
          subst l1
          subst l2
          simp only [Comp.bind_val',Comp.emit_val,ih hr,hw] <;> rfl
        · rename_i hother
          exact False.elim (hother k1 k2 hs ht)
      · rename_i hother
        split
        · rename_i k1 k2 hs ht
          exact False.elim (hother k1 k2 hs ht)
        · exact ih hr

 theorem mapStoredQuotientEdges_cost (G : PivotGraph) {v : ℕ}
    (comp : Fin G.t→Fin G.t) (ids : Fin G.t→Option ℕ) (hv : ∀c k,ids c=some k→k<v)
    (weight : Sym2 (Fin G.t)→ℝ) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (mapStoredQuotientEdges G comp ids hv records).cost≤
      4*(mapQuotientEdgesReference weight comp ids hv (records.map fun r =>(r.source,r.target))).cost := by
  induction records with
  | nil =>simp [mapStoredQuotientEdges,mapQuotientEdgesReference_nil]
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    have h := ih hr
    simp only [mapStoredQuotientEdges,mapQuotientEdgesReference_cons,List.map_cons,
      Comp.bind_cost',Comp.emit_val,Comp.emitN_val,Comp.emit_cost,Comp.emitN_cost,decide_eq_true_eq]
    split_ifs
    · omega
    · simp only [Comp.bind_cost',Comp.emit_val,Comp.emitN_val,Comp.emit_cost,Comp.emitN_cost]
      split
      · rename_i k1 k2 hs ht
        split
        · simp only [Comp.bind_cost',Comp.emit_cost]
          omega
        · rename_i hother
          exact False.elim (hother k1 k2 hs ht)
      · rename_i hother
        split
        · rename_i k1 k2 hs ht
          exact False.elim (hother k1 k2 hs ht)
        · omega

end SSSP.Routing
