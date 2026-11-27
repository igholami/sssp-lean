import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.BandQuotients
import SSSP.Routing.PivotDedup

/-! Erased sample-graph certificates for retained sampled records. The pair-key
reference weight below is used to state graph theorems; record algorithms read
`SampledEdgeRecord.weight` directly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

namespace StoredSampleRecords
variable {G : PivotGraph} {edges : List (Fin G.M)} {k : ℕ}

 theorem fields (out : StoredSampleRecords G edges k) (record : SampledEdgeRecord G)
    (member : record∈out.records) :
    record.source=G.u record.original ∧ record.target=G.v record.original ∧
      record.weight=G.a record.original ∧ record.original∈edges := by
  rw [out.records_eq] at member
  obtain ⟨index,_,rfl⟩ := List.mem_map.mp member
  refine ⟨rfl,rfl,rfl,?_⟩
  have memberInput : (sampledEdgeSpec G out.input out.permutation index).original∈out.input.toList :=
    Array.getElem_mem_toList (out.permutation index).isLt
  exact Eq.mp (congrArg (fun xs : List (Fin G.M) =>
    (sampledEdgeSpec G out.input out.permutation index).original∈xs) out.input_eq) memberInput

 theorem originals_nodup (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges) :
    (out.records.map SampledEdgeRecord.original).Nodup := by
  rw [out.records_eq,List.map_map,List.map_map]
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
  intro i hi j hj equal
  have inputNodup : out.input.toList.Nodup := out.input_eq.symm ▸ simple.nodup
  rw [List.nodup_iff_injective_getElem] at inputNodup
  have getEqual :
      out.input.toList[(out.permutation (Fin.castLE out.range i)).val]'(by
        simpa only [Array.length_toList] using (out.permutation (Fin.castLE out.range i)).isLt)=
      out.input.toList[(out.permutation (Fin.castLE out.range j)).val]'(by
        simpa only [Array.length_toList] using (out.permutation (Fin.castLE out.range j)).isLt) := by
    simpa only [Function.comp_apply,sampledEdgeSpec,Array.getElem_toList] using equal
  have indexEqual := inputNodup getEqual
  have permEqual : out.permutation (Fin.castLE out.range i)=out.permutation (Fin.castLE out.range j) :=
    Fin.ext (congrArg Fin.val indexEqual)
  apply Fin.ext
  exact congrArg (fun z : Fin out.input.size =>z.val) (out.permutation.injective permEqual)

noncomputable def paperWeight (G : PivotGraph) (edges : List (Fin G.M)) (pair : Sym2 (Fin G.t)) : ℝ :=
  if witness : ∃e∈edges,s(G.u e,G.v e)=pair then G.a (Classical.choose witness) else 1

 theorem paperWeight_original (simple : SimpleEdgeList G edges) (e : Fin G.M) (member : e∈edges) :
    paperWeight G edges s(G.u e,G.v e)=G.a e := by
  have witness : ∃e'∈edges,s(G.u e',G.v e')=s(G.u e,G.v e) := ⟨e,member,rfl⟩
  unfold paperWeight
  rw [dif_pos witness]
  have selected := Classical.choose_spec witness
  have injective := simple
  rw [SimpleEdgeList,List.nodup_map_iff_inj_on simple.nodup] at injective
  rw [injective _ selected.1 _ member selected.2]

 theorem paperWeight_record (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges)
    (record : SampledEdgeRecord G) (member : record∈out.records) :
    record.weight=paperWeight G edges s(record.source,record.target) := by
  obtain ⟨source,target,weight,original⟩ := out.fields record member
  rw [source,target,paperWeight_original simple _ original,weight]

 theorem pairs_nodup (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges) :
    (out.records.map fun record =>s(record.source,record.target)).Nodup := by
  have pairMap : (out.records.map fun record =>s(record.source,record.target))=
      (out.records.map SampledEdgeRecord.original).map fun e =>s(G.u e,G.v e) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro record member
    obtain ⟨source,target,_,_⟩ := out.fields record member
    rw [source,target]
    rfl
  rw [pairMap,List.nodup_map_iff_inj_on (out.originals_nodup simple)]
  intro a ha b hb equal
  obtain ⟨ra,hra,rfl⟩ := List.mem_map.mp ha
  obtain ⟨rb,hrb,rfl⟩ := List.mem_map.mp hb
  have injective := simple
  rw [SimpleEdgeList,List.nodup_map_iff_inj_on simple.nodup] at injective
  exact injective _ (out.fields ra hra).2.2.2 _ (out.fields rb hrb).2.2.2 equal

/-- A reference graph view for proofs, with no operational pair lookup. -/
noncomputable def paperGraph (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges) :
    SampleGraph G.t where
  E := (out.records.map fun record =>s(record.source,record.target)).toFinset
  loopless := by
    intro pair member
    obtain ⟨record,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨source,target,_,_⟩ := out.fields record hr
    simpa only [source,target,Sym2.mk_isDiag_iff] using G.loopless record.original
  w := paperWeight G edges
  w_pos := by
    intro pair member
    unfold paperWeight
    split_ifs
    · exact G.a_pos _
    · norm_num
  edgeList := out.records.map fun record =>(record.source,record.target)
  edgeList_nodup := by simpa only [List.map_map,Function.comp_def] using out.pairs_nodup simple
  mem_E_iff := by intro pair;simp [List.mem_toFinset,List.mem_map]

 theorem paperGraph_weights (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges) :
    ∀record∈out.records,record.weight=(out.paperGraph simple).w s(record.source,record.target) :=
  out.paperWeight_record simple

 theorem paperGraph_size (out : StoredSampleRecords G edges k) (simple : SimpleEdgeList G edges) :
    (out.paperGraph simple).E.card=k := by
  change (out.records.map fun record =>s(record.source,record.target)).toFinset.card=k
  rw [List.toFinset_card_of_nodup (out.pairs_nodup simple),List.length_map,out.length]

end StoredSampleRecords
end SSSP.Routing
