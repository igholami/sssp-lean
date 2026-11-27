import SSSP.Outer.StoredNumericInnerOrderSemantics
import SSSP.Outer.StoredNumericInnerForest

/-! Actual part-to-block caches certify independent component event streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

 theorem StoredNumericInnerEvent.source_block (e : StoredNumericInnerEvent prelude parts) :
    parts.partBlock e.original.2.sourcePart=e.original.1 := by
  have hp := StoredNumericPartData.partBlock_of_mem prelude parts e.original.2.sourcePart e.original.2.source
    (by rw [parts.part_eq];exact e.original.2.sourcePart_eq.symm)
  have hs : stars.blocks.stateBlock e.original.2.source=e.original.1 := by
    rw [e.original.2.source_eq,←stars.source.part_eq]
    exact (stars.trees e.original.1).data.state_part _
  exact hp.symm.trans hs

 theorem StoredNumericInnerEvent.target_block (e : StoredNumericInnerEvent prelude parts) :
    parts.partBlock e.original.2.targetPart=e.original.1 := by
  have hp := StoredNumericPartData.partBlock_of_mem prelude parts e.original.2.targetPart e.original.2.target
    (by rw [parts.part_eq];exact e.original.2.targetPart_eq.symm)
  have hs : stars.blocks.stateBlock e.original.2.target=e.original.1 := by
    rw [e.original.2.target_eq,←stars.source.part_eq]
    exact (stars.trees e.original.1).data.state_part _
  exact hp.symm.trans hs

 theorem StoredNumericInnerEvent.same_group_block (a b : StoredNumericInnerEvent prelude parts)
    (same : parts.partBlock a.original.2.sourcePart=parts.partBlock b.original.2.sourcePart) :
    a.original.1=b.original.1 := a.source_block.symm.trans (same.trans b.source_block)
 theorem buildNumericInnerBlock_metadata (B : Fin stars.blocks.size) :
    (∀e∈(buildNumericInnerBlock prelude parts B).val,e.original.1=B) ∧
    (∀a∈(buildNumericInnerBlock prelude parts B).val,
      ∀b∈(buildNumericInnerBlock prelude parts B).val,
        a.classID≤b.classID ↔ a.lower≤b.lower) := by
  unfold buildNumericInnerBlock
  simp only [Comp.emit_val]
  split
  · rename_i take
    have hns : 2≤columns.counts B.castSucc :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : prelude.alignment.alignment.aligned B=false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases hf : prelude.alignment.alignment.aligned B <;> simp_all
    let sources := readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h => h)
    simp only [Comp.bind_val',Comp.map_val]
    change (∀e∈(orderNumericInnerBlock B hns sources.val).val.events,e.original.1=B) ∧
      (∀a∈(orderNumericInnerBlock B hns sources.val).val.events,
        ∀b∈(orderNumericInnerBlock B hns sources.val).val.events,a.classID≤b.classID ↔ a.lower≤b.lower)
    constructor
    · intro e he
      have hm : e.original∈((orderNumericInnerBlock B hns sources.val).val.events.map StoredNumericInnerEvent.original) :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      have hp := (orderNumericInnerBlock B hns sources.val).val.originals_perm
      obtain ⟨source,hs,hsource⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
      exact (congrArg Sigma.fst hsource).symm
    · intro a ha b hb
      exact orderNumericInnerBlock_key_le_iff B hns sources.val ha hb
  · simp

 theorem StoredNumericInnerStream.member_cache
    (stream : StoredNumericInnerStream prelude parts)
    (e : StoredNumericInnerEvent prelude parts) (he : e∈stream.events) :
    e∈stream.cache e.original.1 := by
  rw [stream.events_eq] at he
  obtain ⟨B,hB,he⟩ := List.mem_flatMap.mp he
  have hmem : e∈(buildNumericInnerBlock prelude parts B).val := by
    rw [←stream.cache_eq]
    exact he
  have htag := (buildNumericInnerBlock_metadata B).1 e hmem
  rw [htag]
  exact he

 theorem StoredNumericInnerStream.key_le_iff_same_block
    (stream : StoredNumericInnerStream prelude parts)
    (a b : StoredNumericInnerEvent prelude parts)
    (ha : a∈stream.events) (hb : b∈stream.events) (same : a.original.1=b.original.1) :
    a.classID≤b.classID ↔ a.lower≤b.lower := by
  have ha' := StoredNumericInnerStream.member_cache stream a ha
  have hb' := StoredNumericInnerStream.member_cache stream b hb
  rw [←same] at hb'
  rw [stream.cache_eq] at ha' hb'
  exact (buildNumericInnerBlock_metadata a.original.1).2 a ha' b hb'

 theorem StoredNumericInnerForest.records_grouped_order (out : StoredNumericInnerForest prelude parts) :
    out.records.Pairwise (fun a b => parts.partBlock a.1=parts.partBlock b.1 → a.2.2≤b.2.2) := by
  rw [out.records_eq,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ out.class_order
  intro a b ha hb hkey hgroup
  have hsame : a.original.1=b.original.1 := StoredNumericInnerEvent.same_group_block a b hgroup
  exact (StoredNumericInnerStream.key_le_iff_same_block out.stream a b
    (out.ordered_perm.mem_iff.mp ha) (out.ordered_perm.mem_iff.mp hb) hsame).mp hkey

 theorem StoredNumericInnerForest.records_group_stable (out : StoredNumericInnerForest prelude parts) :
    ∀r∈out.records,parts.partBlock r.1=parts.partBlock r.2.1 := by
  intro r hr
  rw [out.records_eq] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact e.source_block.trans e.target_block.symm

 theorem StoredNumericInnerForest.records_positive (out : StoredNumericInnerForest prelude parts) :
    ∀r∈out.records,0<r.2.2 := by
  intro r hr
  rw [out.records_eq] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact e.lower_pos

end SSSP.Outer
