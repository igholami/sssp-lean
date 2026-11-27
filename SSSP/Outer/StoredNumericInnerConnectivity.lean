import SSSP.Outer.StoredNumericInnerEventMembership
import SSSP.Outer.StoredNumericGlobalTerminals
import SSSP.Outer.StoredNumericPrunedInnerForest

/-! The actual inner forest components are exactly the computed global
terminal components. Below-cutoff tree edges already have identical part IDs;
all remaining unaligned selected edges occur in the executed inner stream. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

noncomputable abbrev numericInnerUnionOps (out : StoredNumericInnerForest prelude parts) :=
  out.records.map (fun r => UFOp.union r.1 r.2.1)

 theorem numericSelectedUnaligned_innerUnion (out : StoredNumericInnerForest prelude parts)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B=false)
    (e : Fin (stars.trees B).data.graph.m) (selected : e∈(stars.trees B).selection.selected) :
    ufEquiv (numericInnerUnionOps out)
      (parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e)))
      (parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e))) := by
  by_cases below : (stars.trees B).data.graph.w e<prelude.cutoff B
  · rw [numericSelectedBelow_part_eq B e selected below]
    exact Relation.EqvGen.refl _
  have above := le_of_not_gt below
  have hmem : e∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val.map
      StoredNumericSignificantEdge.edge := by
    rw [readStoredNumericSignificantEdges_ids]
    exact List.mem_filter.mpr ⟨selected,decide_eq_true above⟩
  obtain ⟨source,hs,he⟩ := List.mem_map.mp hmem
  have hns := numericBlockEdge_count_two (prelude:=prelude) B e
  obtain ⟨r,hr,hu,hv⟩ := out.significant_present B hal hns source hs
  have hsrc : source.sourcePart=parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e)) := by
    rw [source.sourcePart_eq,source.source_eq,he]
  have hdst : source.targetPart=parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e)) := by
    rw [source.targetPart_eq,source.target_eq,he]
  have direct : ufEquiv (numericInnerUnionOps out) r.1 r.2.1 :=
    Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  rw [hu,hv,hsrc,hdst] at direct
  exact direct

 theorem numericGlobalEdge_innerUnion (out : StoredNumericInnerForest prelude parts)
    (terminals : StoredNumericGlobalTerminals prelude parts) {a b : Fin parts.components.size}
    (hm : (a,b)∈terminals.edges) : ufEquiv (numericInnerUnionOps out) a b := by
  rw [terminals.edges_eq,readNumericGlobalPartEdges_val,List.mem_flatMap] at hm
  obtain ⟨B,hB,hm⟩ := hm
  split at hm
  · simp only [List.not_mem_nil] at hm
  · rename_i hal
    have hal := Bool.eq_false_iff.mpr hal
    rw [readNumericGlobalBlockEdges_val,List.mem_map] at hm
    obtain ⟨e,he,hpair⟩ := hm
    obtain ⟨ha,hb⟩ := Prod.mk.inj hpair
    have hh := numericSelectedUnaligned_innerUnion out B hal e he
    rw [ha,hb] at hh
    exact hh

 theorem StoredNumericInnerForest.sameComponent (out : StoredNumericInnerForest prelude parts)
    (terminals : StoredNumericGlobalTerminals prelude parts) (a b : Fin parts.components.size) :
    out.raw.forest.sameComponent (enumeratedKruskalLeaf out.records a) (enumeratedKruskalLeaf out.records b) ↔
      terminals.partition.part a=terminals.partition.part b := by
  rw [out.raw.connected]
  constructor
  · intro path
    induction path with
    | rel a b hab =>
      obtain ⟨r,hr,heq⟩ := List.mem_map.mp hab
      obtain ⟨rfl,rfl⟩ := UFOp.union.inj heq
      rw [out.records_eq] at hr
      obtain ⟨event,he,rfl⟩ := List.mem_map.mp hr
      have hstream := out.ordered_perm.mem_iff.mp he
      have hal := out.stream.unaligned event hstream
      change terminals.partition.part event.original.2.sourcePart=terminals.partition.part event.original.2.targetPart
      rw [event.original.2.sourcePart_eq,event.original.2.targetPart_eq,event.original.2.source_eq,event.original.2.target_eq]
      exact terminals.unaligned_selected_edge event.original.1 hal event.original.2.edge event.original.2.selected
    | refl => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  · intro same
    have path := (terminals.partition.same_iff a b).mp same
    clear same
    induction path with
    | rel a b hab =>
      obtain ⟨pair,hm,he⟩ := List.mem_map.mp hab
      obtain ⟨rfl,rfl⟩ := UFOp.union.inj he
      exact numericGlobalEdge_innerUnion out terminals hm
    | refl a => exact Relation.EqvGen.refl _
    | symm a b hab ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c hab hbc ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

 theorem StoredNumericPrunedInnerForest.sameComponent (out : StoredNumericPrunedInnerForest prelude parts)
    (terminals : StoredNumericGlobalTerminals prelude parts) (a b : Fin parts.components.size) :
    out.result.forest.sameComponent (out.result.terminalLeaf a) (out.result.terminalLeaf b) ↔
      terminals.partition.part a=terminals.partition.part b := by
  have hs : out.result.forest.sameComponent (out.result.terminalLeaf a) (out.result.terminalLeaf b) ↔
      out.source.raw.forest.sameComponent (enumeratedKruskalLeaf out.source.records a) (enumeratedKruskalLeaf out.source.records b) := by
    rw [←out.flattened.sameComponent]
    have h := out.result.lca_raw a b
    rw [←not_iff_not]
    rw [←out.result.forest.lca_eq_none_iff,←out.flattened.rewired.forest.lca_eq_none_iff]
    rw [←h,Option.map_eq_none_iff]
  exact hs.trans (out.source.sameComponent terminals a b)
end SSSP.Outer
