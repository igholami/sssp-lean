import SSSP.Outer.OuterInnerOrderSemantics
import SSSP.Outer.OuterInnerForest
import SSSP.Outer.OuterGlobalFiberRelation
import SSSP.Primitives.KruskalEnumeratedGroups

/-! The actual inner streams are real-weight ordered inside each computed
component group. Global integer buckets may interleave blocks freely. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

 theorem outerGlobal_same_terminal_ord_block (ox oy : StateVertex (outerRadialParams D cert hmst))
    (same : terminals.stateTerminal (index (.ord ox))=terminals.stateTerminal (index (.ord oy))) :
    (outerRadialParams D cert hmst).blockOf ox=(outerRadialParams D cert hmst).blockOf oy := by
  have h := outerGlobalTerminals_same_coarse terminals same
  simp only [Equiv.symm_apply_apply] at h
  rcases h with h|⟨B,ox',oy',hns,hal,hx,hy,hxB,hyB⟩
  · obtain ⟨oy',hy,hyB⟩ := sameOuterPart_ordinary_block (mkOuterGridCtxOf D cert hmst p.inputs) h
      ((outerRadialParams D cert hmst).blockOf ox) ox (Equiv.symm_apply_apply _ _) rfl
    simp only [Equiv.symm_apply_apply,AugState.ord.injEq] at hy
    subst oy'
    exact hyB.symm
  · simp only [Equiv.symm_apply_apply,AugState.ord.injEq] at hx hy
    subst ox'
    subst oy'
    exact hxB.trans hyB.symm

 theorem OuterInnerEvent.same_group_block
    (a b : OuterInnerEvent p index parts terminals.trees)
    (same : terminals.partition.part a.original.2.source=terminals.partition.part b.original.2.source) :
    a.original.1=b.original.1 := by
  rw [a.original.2.source_eq,b.original.2.source_eq] at same
  change terminals.stateTerminal
      (index (.ord (blockStateEquiv _ a.original.1 ((blockMultigraph _ a.original.1).u a.original.2.edge)).val))=
    terminals.stateTerminal
      (index (.ord (blockStateEquiv _ b.original.1 ((blockMultigraph _ b.original.1).u b.original.2.edge)).val)) at same
  have h := outerGlobal_same_terminal_ord_block terminals _ _ same
  simpa only [(blockStateEquiv _ a.original.1 ((blockMultigraph _ a.original.1).u a.original.2.edge)).property,
    (blockStateEquiv _ b.original.1 ((blockMultigraph _ b.original.1).u b.original.2.edge)).property] using h

 theorem buildOuterInnerBlock_metadata (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (∀e∈(buildOuterInnerBlock p index parts terminals.trees B).val,e.original.1=B) ∧
    (∀a∈(buildOuterInnerBlock p index parts terminals.trees B).val,
      ∀b∈(buildOuterInnerBlock p index parts terminals.trees B).val,
        a.classID≤b.classID ↔ a.lower≤b.lower) := by
  unfold buildOuterInnerBlock
  simp only [Comp.emit_val]
  split
  · rename_i take
    have hns : 2≤blockSize (outerRadialParams D cert hmst) B :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : p.inputs.aligned B=false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases hf : p.inputs.aligned B <;> simp_all
    let sources := readOuterInnerSources p index parts terminals.trees B hal hns (terminals.trees B).selected (fun _ h => h)
    simp only [Comp.bind_val',Comp.map_val]
    change (∀e∈(orderOuterInnerBlock B hns sources.val).val.events,e.original.1=B) ∧
      (∀a∈(orderOuterInnerBlock B hns sources.val).val.events,
        ∀b∈(orderOuterInnerBlock B hns sources.val).val.events,a.classID≤b.classID ↔ a.lower≤b.lower)
    constructor
    · intro e he
      have hm : e.original∈((orderOuterInnerBlock B hns sources.val).val.events.map OuterInnerEvent.original) :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      have hp := (orderOuterInnerBlock B hns sources.val).val.originals_perm
      obtain ⟨source,hs,hsource⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
      exact (congrArg Sigma.fst hsource).symm
    · intro a ha b hb
      exact orderOuterInnerBlock_key_le_iff B hns sources.val ha hb
  · simp

 theorem OuterInnerStream.member_cache
    (stream : OuterInnerStream p index parts terminals.trees)
    (e : OuterInnerEvent p index parts terminals.trees) (he : e∈stream.events) :
    e∈stream.cache e.original.1 := by
  rw [stream.events_eq] at he
  obtain ⟨B,hB,he⟩ := List.mem_flatMap.mp he
  have hmem : e∈(buildOuterInnerBlock p index parts terminals.trees B).val := by
    rw [←stream.cache_eq]
    exact he
  have htag := (buildOuterInnerBlock_metadata terminals B).1 e hmem
  rw [htag]
  exact he

 theorem OuterInnerStream.key_le_iff_same_block
    (stream : OuterInnerStream p index parts terminals.trees)
    (a b : OuterInnerEvent p index parts terminals.trees)
    (ha : a∈stream.events) (hb : b∈stream.events) (same : a.original.1=b.original.1) :
    a.classID≤b.classID ↔ a.lower≤b.lower := by
  have ha' := OuterInnerStream.member_cache terminals stream a ha
  have hb' := OuterInnerStream.member_cache terminals stream b hb
  rw [←same] at hb'
  rw [stream.cache_eq] at ha' hb'
  exact (buildOuterInnerBlock_metadata terminals a.original.1).2 a ha' b hb'

 theorem OuterInnerForest.records_grouped_order (out : OuterInnerForest p index parts terminals.trees) :
    out.records.Pairwise (fun a b => terminals.partition.part a.1=terminals.partition.part b.1 → a.2.2≤b.2.2) := by
  rw [out.records_eq,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ out.class_order
  intro a b ha hb hkey hgroup
  have hsame : a.original.1=b.original.1 := OuterInnerEvent.same_group_block terminals a b hgroup
  exact (OuterInnerStream.key_le_iff_same_block terminals out.stream a b
    (out.ordered_perm.mem_iff.mp ha) (out.ordered_perm.mem_iff.mp hb) hsame).mp hkey

 theorem OuterInnerForest.records_group_stable (out : OuterInnerForest p index parts terminals.trees) :
    ∀r∈out.records,terminals.partition.part r.1=terminals.partition.part r.2.1 := by
  intro r hr
  rw [out.records_eq] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact OuterInnerEvent.preserves_terminal p index parts terminals e

 theorem OuterInnerForest.records_positive (out : OuterInnerForest p index parts terminals.trees) :
    ∀r∈out.records,0<r.2.2 := by
  intro r hr
  rw [out.records_eq] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact e.lower_pos

end SSSP.Outer
