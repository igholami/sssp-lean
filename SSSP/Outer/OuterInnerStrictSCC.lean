import SSSP.Outer.OuterInnerOriginalCompleteness
import SSSP.Outer.OuterInnerNoActivation
import SSSP.Outer.OuterInnerCutoff
import SSSP.Outer.OuterInnerForestSemantics
import SSSP.Outer.OuterGlobalBlockSeparation

/-! Actual inner bottlenecks give the original graph's strict SCC relation at
every emitted inner node height. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInnerForest_strict_scc
    (boundary : OuterInnerEvent p index parts terminals.trees)
    (hb : boundary∈(buildOuterInnerForest p index parts terminals.trees).val.stream.events)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=boundary.original.1)
    (s t : Fin (outerStateGraph D cert hmst).N)
    (hs : (outerStateEquiv D cert hmst).symm s=.ord ox) :
    let raw := (buildOuterInnerForest p index parts terminals.trees).val
    forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf
      (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))<(boundary.lower : WithTop ℝ) ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<boundary.lower)
        s t := by
  let raw := (buildOuterInnerForest p index parts terminals.trees).val
  let y := (outerStateEquiv D cert hmst).symm t
  change forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf
      (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))<(boundary.lower : WithTop ℝ) ↔ _
  have hforest := buildOuterInnerForest_strict_threshold terminals
    (parts.part (index (.ord ox))) (parts.part (index y)) boundary.lower boundary.lower_pos
  dsimp only at hforest
  rw [hforest]
  have hsame := outerGlobal_same_unaligned_block terminals boundary.original.1 boundary.original.2.unaligned ox
    (blockStateEquiv _ boundary.original.1 ((blockMultigraph _ boundary.original.1).u boundary.original.2.edge)).val
    hxB (blockStateEquiv _ boundary.original.1 ((blockMultigraph _ boundary.original.1).u boundary.original.2.edge)).property
  have hu : terminals.partition.part (parts.part (index (.ord ox)))=
      terminals.partition.part boundary.original.2.source := by
    rw [boundary.original.2.source_eq]
    exact hsame
  rw [outerInner_records_strict_boundary terminals raw boundary hb _ _ hu]
  have hcut := OuterInnerStream.lower_ge_cutoff terminals raw.stream boundary hb
  have hcanonical : boundary.original.2.edge∈(blockMST (outerRadialParams D cert hmst) boundary.original.1).edges := by
    have hh := boundary.original.2.selected
    rw [←List.mem_toFinset,(terminals.trees boundary.original.1).selected_spec,
      (terminals.trees boundary.original.1).tree_eq] at hh
    exact hh
  have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) boundary.original.1 _ hcanonical
  have hjoin : Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals raw) boundary.lower)
      (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t))) ↔
      OuterJoinConnected D cert hmst (fun w => w<boundary.lower) (.ord ox) y := by
    constructor
    · exact outerInnerOriginal_connected_sound terminals raw boundary.original.1 ox hxB boundary.lower hcut y
    · apply outerInnerOriginal_connected_complete terminals raw boundary.original.1 boundary.original.2.unaligned
        hns ox hxB boundary.lower ?_ y
      intro z hz th hth hlt
      have hg := outerInnerEvent_twice_lower_lt_theta boundary z hz th hth
      linarith [boundary.lower_pos]
  rw [hjoin]
  have hscc := outerStateGraph_scc_iff_join D cert hmst (leW:=fun w => w<boundary.lower)
    boundary.lower_pos (by intro a c hac hc;exact hac.trans_lt hc) s t
  rw [hs] at hscc
  exact hscc.symm

end SSSP.Outer
