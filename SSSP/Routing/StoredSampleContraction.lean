import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.BandQuotients

/-! Contraction of the retained sampled forest reads the stored weight and
stored endpoints. The pair-key function occurs only in erased refinement. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def contractStoredBelow (G : PivotGraph) (exponent : ℕ) (lower : ℝ) :
    SmallLargeUF G.t → List (SampledEdgeRecord G) →
      Comp (SmallLargeUF G.t × List (SampledEdgeRecord G))
  | uf,[] =>Comp.pure (uf,[])
  | uf,record::rest =>
    Comp.bind (Comp.emit .arrayRead record.weight) fun weight =>
    Comp.bind (Comp.doubleReal exponent weight) fun scaled =>
    Comp.bind (Comp.realLt scaled lower) fun light =>
      if light then
        Comp.bind (Comp.emitN .arrayRead 2 (record.source,record.target)) fun ends =>
        Comp.bind (slUnion uf ends.1 ends.2) fun result =>
          contractStoredBelow G exponent lower result.2.2.2 rest
      else Comp.pure (uf,record::rest)

 theorem contractStoredBelow_reference (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (uf : SmallLargeUF G.t) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    let actual := (contractStoredBelow G exponent lower uf records).val
    (actual.1,actual.2.map fun e =>(e.source,e.target))=
      (contractBelow weight exponent lower uf (records.map fun e =>(e.source,e.target))).val := by
  induction records generalizing uf with
  | nil =>rfl
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [contractStoredBelow,contractBelow,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
      Comp.doubleReal_val,List.map_cons,hw]
    split_ifs
    · exact ih _ hr
    · rfl

 theorem contractStoredBelow_records_sublist (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (uf : SmallLargeUF G.t) (records : List (SampledEdgeRecord G)) :
    (contractStoredBelow G exponent lower uf records).val.2.Sublist records := by
  induction records generalizing uf with
  | nil =>exact List.Sublist.refl []
  | cons record rest ih =>
    simp only [contractStoredBelow,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
    split_ifs
    · exact (ih _).cons _
    · exact List.Sublist.refl _

 theorem contractStoredBelow_cost (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (weight : Sym2 (Fin G.t) → ℝ) (uf : SmallLargeUF G.t) (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (contractStoredBelow G exponent lower uf records).cost≤
      4*(contractBelow weight exponent lower uf (records.map fun e =>(e.source,e.target))).cost := by
  induction records generalizing uf with
  | nil =>simp [contractStoredBelow,contractBelow]
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    simp only [contractStoredBelow,contractBelow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.emitN_cost,Comp.emitN_val,Comp.doubleReal_cost,Comp.doubleReal_val,
      Comp.realLt_cost,List.map_cons,hw]
    split_ifs
    · have h := ih (slUnion uf record.source record.target).val.2.2.2 hr
      simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
      omega
    · simp only [Comp.pure_cost]
      omega
end SSSP.Routing
