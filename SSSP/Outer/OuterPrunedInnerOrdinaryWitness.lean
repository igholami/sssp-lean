import SSSP.Outer.OuterPrunedInnerOrder
import SSSP.Outer.OuterInnerConnectivity
import SSSP.Primitives.KruskalNodeWitness

/-! Every nonzero inner node belongs to an actual ordinary block, witnessed
by a copied input event and a retained terminal below the node. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterPrunedInnerForest buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem buildOuterPrunedInnerForest_ordinary_witness :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    ∀r,out.result.height r≠0 →
      ∃(B : Fin (outerRadialParams D cert hmst).numBlocks)
        (ox : StateVertex (outerRadialParams D cert hmst)) (t : Fin parts.size),
        p.inputs.aligned B=false ∧ 2≤blockSize (outerRadialParams D cert hmst) B ∧
        (outerRadialParams D cert hmst).blockOf ox=B ∧
        out.result.forest.IsAncestor r (out.result.terminalLeaf t) ∧
        terminals.partition.part t=terminals.stateTerminal (index (.ord ox)) := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  let raw := out.source
  have hsource : raw=(buildOuterInnerForest p index parts terminals.trees).val := buildOuterPrunedInnerForest_source terminals
  have hheightEq : raw.index.height=(buildKruskalMerges (enumeratedKruskalLeaf raw.records)
      (enumerateKruskalEvents raw.records).val).val.height := by
    rw [hsource]
    exact buildOuterInnerForest_height terminals
  have hparentEq : raw.index.forest.parent=(buildKruskalMerges (enumeratedKruskalLeaf raw.records)
      (enumerateKruskalEvents raw.records).val).val.parent := by
    rw [hsource]
    exact buildOuterInnerForest_parent terminals
  have hleafEq : raw.index.leaf=enumeratedKruskalLeaf raw.records := by
    rw [hsource]
    exact buildOuterInnerForest_leaf terminals
  change ∀r,out.result.height r≠0 → _
  intro r hr
  obtain ⟨t,ht⟩ := out.result.terminal_descendant r
  let w := out.result.embed r
  have hheight : raw.index.height w≠0 := by
    intro hz
    apply hr
    rw [out.result.height_eq]
    change out.source.index.height w=0
    exact hz
  rw [hheightEq] at hheight
  obtain ⟨f,hf,hfn,hfw,hne,hlca⟩ := buildKruskalMerges_nonzero_event_lca_witness
    (enumeratedKruskalLeaf raw.records) (enumeratedKruskalLeaf_injective raw.records)
    (enumerateKruskalEvents raw.records).val (enumerateKruskalEvents_order raw.records)
    (enumerateKruskalEvents_leaf_floor raw.records) raw.index.forest
    hparentEq w hheight
  let record : WeightedMergeRecord parts.size := (f.src,f.dst,f.weight)
  have hm : record∈raw.records := by
    have hh : record∈(enumerateKruskalEvents raw.records).val.map (fun e => (e.src,e.dst,e.weight)) :=
      List.mem_map.mpr ⟨f,hf,rfl⟩
    simpa only [enumerateKruskalEvents_records] using hh
  rw [raw.records_eq] at hm
  obtain ⟨event,hev,heq⟩ := List.mem_map.mp hm
  have hsrc : event.original.2.source=f.src := congrArg Prod.fst heq
  have ha := (raw.index.forest.lca_is_common_ancestor hlca).1
  have hb : raw.index.forest.IsAncestor w (raw.index.leaf t) := by
    have hh := (out.result.ancestor_raw_iff r (out.result.terminalLeaf t)).mp ht
    rw [out.result.embed_terminalLeaf] at hh
    have hraw := (out.flattened.rewired.ancestor _ _ (out.flattened.terminal_kept t)).mp hh
    have hhraw := hraw.1
    change out.source.index.forest.IsAncestor w (out.source.index.leaf t) at hhraw
    exact hhraw
  rw [←hleafEq] at ha
  have hc : raw.index.forest.sameComponent (raw.index.leaf f.src) (raw.index.leaf t) :=
    (raw.index.forest.sameComponent_iff_exists_common _ _).mpr ⟨w,ha,hb⟩
  have hroots := buildOuterInnerForest_root_iff p index parts terminals f.src t
  dsimp only at hroots
  rw [←hsource] at hroots
  have hids := hroots.mp hc
  let B := event.original.1
  let ox := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).u event.original.2.edge)).val
  have hcanonical : event.original.2.edge∈(blockMST (outerRadialParams D cert hmst) B).edges := by
    have hh := event.original.2.selected
    rw [←List.mem_toFinset,(terminals.trees B).selected_spec,(terminals.trees B).tree_eq] at hh
    exact hh
  refine ⟨B,ox,t,event.original.2.unaligned,blockSize_ge_two_of_mem_blockMST _ B _ hcanonical,
    (blockStateEquiv _ B ((blockMultigraph _ B).u event.original.2.edge)).property,ht,?_⟩
  rw [←hids,←hsrc,event.original.2.source_eq]
  rfl

end SSSP.Outer
