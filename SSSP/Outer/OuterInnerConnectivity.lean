import SSSP.Outer.OuterInnerForest
import SSSP.Primitives.KruskalMergeConnectivity

/-! The actual inner event stream contracts exactly the computed global
terminal classes. Subthreshold selected edges were already contracted by the
part construction; every other nontrivial selected edge is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (terminals : OuterGlobalTerminals p index parts)

namespace OuterInnerStream
variable (stream : OuterInnerStream p index parts terminals.trees)

def unionOps : List (UFOp parts.size) :=
  stream.events.map fun event => .union event.original.2.source event.original.2.target

theorem contains_selected (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B=false) (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e∈(terminals.trees B).selected)
    (hw : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    ∃event∈stream.events,
      event.original.2.source=outerBlockPart p index parts B ((blockMultigraph _ B).u e) ∧
      event.original.2.target=outerBlockPart p index parts B ((blockMultigraph _ B).v e) := by
  let sources := readOuterInnerSources p index parts terminals.trees B hal hns
    (terminals.trees B).selected (fun _ h => h)
  have hmem : e∈sources.val.map OuterInnerSource.edge := by
    rw [readOuterInnerSources_edgeIDs]
    exact List.mem_filter.mpr ⟨he,decide_eq_true hw⟩
  obtain ⟨source,hs,hsource⟩ := List.mem_map.mp hmem
  have hp := buildOuterInnerBlock_originals_perm p index parts terminals.trees B hal hns
  have horiginal : (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) ×
      OuterInnerSource p index parts terminals.trees B) ∈
      (buildOuterInnerBlock p index parts terminals.trees B).val.map OuterInnerEvent.original :=
    hp.mem_iff.mpr (List.mem_map.mpr ⟨source,hs,rfl⟩)
  obtain ⟨event,hev,horiginal⟩ := List.mem_map.mp horiginal
  refine ⟨event,?_,?_,?_⟩
  · rw [stream.events_eq]
    apply List.mem_flatMap.mpr
    refine ⟨B,List.mem_finRange _,?_⟩
    rw [stream.cache_eq]
    exact hev
  · rw [horiginal]
    simpa only [hsource] using source.source_eq
  · rw [horiginal]
    simpa only [hsource] using source.target_eq

theorem connected_terminal {u v : Fin parts.size}
    (h : ufEquiv (OuterInnerStream.unionOps p index parts terminals stream) u v) :
    terminals.partition.part u=terminals.partition.part v := by
  induction h with
  | rel a b hab =>
    obtain ⟨event,he,hab⟩ := List.mem_map.mp hab
    cases hab
    exact OuterInnerEvent.preserves_terminal p index parts terminals event
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem selected_connected (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B=false)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e∈(terminals.trees B).selected) :
    ufEquiv (OuterInnerStream.unionOps p index parts terminals stream)
      (outerBlockPart p index parts B ((blockMultigraph _ B).u e))
      (outerBlockPart p index parts B ((blockMultigraph _ B).v e)) := by
  by_cases hns : 2≤blockSize (outerRadialParams D cert hmst) B
  · by_cases hw : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
    · obtain ⟨event,hev,hs,ht⟩ := OuterInnerStream.contains_selected p index parts terminals stream B hal hns e he hw
      apply Relation.EqvGen.rel
      exact List.mem_map.mpr ⟨event,hev,by rw [hs,ht]⟩
    · have heq := outerSelectedBelow_part_eq p index parts terminals.trees B hns e he (lt_of_not_ge hw)
      rw [heq]
      exact Relation.EqvGen.refl _
  · have heq : (blockMultigraph (outerRadialParams D cert hmst) B).u e=
        (blockMultigraph (outerRadialParams D cert hmst) B).v e := by
      apply Fin.ext
      have hu := ((blockMultigraph (outerRadialParams D cert hmst) B).u e).isLt
      have hv := ((blockMultigraph (outerRadialParams D cert hmst) B).v e).isLt
      change _<blockSize (outerRadialParams D cert hmst) B at hu hv
      omega
    rw [heq]
    exact Relation.EqvGen.refl _

theorem terminal_connected {u v : Fin parts.size}
    (h : terminals.partition.part u=terminals.partition.part v) :
    ufEquiv (OuterInnerStream.unionOps p index parts terminals stream) u v := by
  have hc := (terminals.partition.same_iff u v).mp h
  clear h
  induction hc with
  | rel a b hab =>
    obtain ⟨pair,hpair,hpairEq⟩ := List.mem_map.mp hab
    have heq : pair=(a,b) := by cases pair; cases hpairEq; rfl
    subst pair
    rw [terminals.edges_eq,readOuterGlobalPartEdges_val] at hpair
    obtain ⟨B,_,hB⟩ := List.mem_flatMap.mp hpair
    cases hal : p.inputs.aligned B
    · simp only [hal,Bool.false_eq_true,ite_false,readOuterGlobalBlockEdges_val] at hB
      obtain ⟨e,he,hee⟩ := List.mem_map.mp hB
      have hh := OuterInnerStream.selected_connected p index parts terminals stream B hal e he
      cases hee
      exact hh
    · simp only [hal,ite_true,List.not_mem_nil] at hB
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c h₁ h₂ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem connected_iff_terminal (u v : Fin parts.size) :
    ufEquiv (OuterInnerStream.unionOps p index parts terminals stream) u v ↔
      terminals.partition.part u=terminals.partition.part v :=
  ⟨OuterInnerStream.connected_terminal p index parts terminals stream,OuterInnerStream.terminal_connected p index parts terminals stream⟩

end OuterInnerStream

private theorem enumerated_unionOps {r : ℕ} (records : List (WeightedMergeRecord r)) :
    kruskalUnionOps (enumerateKruskalEvents records).val =
      records.map (fun record => UFOp.union record.1 record.2.1) := by
  have h := congrArg (List.map (fun record : WeightedMergeRecord r => UFOp.union record.1 record.2.1))
    (enumerateKruskalEvents_records records)
  simpa only [kruskalUnionOps,List.map_map,Function.comp_def] using h

namespace OuterInnerForest
variable (out : OuterInnerForest p index parts terminals.trees)

theorem recordOps_perm :
    (out.records.map (fun record => UFOp.union record.1 record.2.1)).Perm
      (OuterInnerStream.unionOps p index parts terminals out.stream) := by
  rw [out.records_eq,List.map_map]
  simpa only [OuterInnerEvent.rounded,Function.comp_def,OuterInnerStream.unionOps] using
    out.ordered_perm.map (fun event => UFOp.union event.original.2.source event.original.2.target)

theorem recordOps_connected_iff (u v : Fin parts.size) :
    ufEquiv (out.records.map (fun record => UFOp.union record.1 record.2.1)) u v ↔
      terminals.partition.part u=terminals.partition.part v := by
  have hrel : (fun a b => UFOp.union a b∈out.records.map (fun record => UFOp.union record.1 record.2.1)) =
      (fun a b => UFOp.union a b∈OuterInnerStream.unionOps p index parts terminals out.stream) := by
    funext a b
    exact propext (OuterInnerForest.recordOps_perm p index parts terminals out).mem_iff
  change Relation.EqvGen _ u v ↔ _
  rw [hrel]
  exact OuterInnerStream.connected_iff_terminal p index parts terminals out.stream u v

end OuterInnerForest

attribute [local irreducible] buildOuterInnerStream storedBucketOrder copyOuterInnerRounded
  buildEnumeratedKruskalLeaves enumerateKruskalEvents

theorem buildOuterInnerForest_root_iff (u v : Fin parts.size) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    out.index.forest.rootOf (out.index.leaf u)=out.index.forest.rootOf (out.index.leaf v) ↔
      terminals.partition.part u=terminals.partition.part v := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  let leaves := (buildEnumeratedKruskalLeaves out.records).val
  let events := (enumerateKruskalEvents out.records).val
  have hinj : Function.Injective leaves := by
    intro a b he
    rw [show leaves=enumeratedKruskalLeaf out.records from buildEnumeratedKruskalLeaves_val out.records] at he
    apply Fin.ext
    exact congrArg (fun z : Fin (parts.size+out.records.length) => z.val) he
  have hf : ∀e∈events,∀r,(leaves r).val<e.node.val := by
    rw [show leaves=enumeratedKruskalLeaf out.records from buildEnumeratedKruskalLeaves_val out.records]
    exact enumerateKruskalEvents_leaf_floor out.records
  have hc := buildKruskalMergeIndex_connected leaves hinj events
    (enumerateKruskalEvents_order out.records) hf u v
  change (buildKruskalMergeIndex leaves events (enumerateKruskalEvents_order out.records) hf).val.forest.sameComponent
    (leaves u) (leaves v) ↔ _
  rw [hc,enumerated_unionOps]
  exact OuterInnerForest.recordOps_connected_iff p index parts terminals out u v

end SSSP.Outer
