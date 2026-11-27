import SSSP.Outer.OuterGlobalAttachmentHeight
import SSSP.Outer.OuterInnerSources
import SSSP.Local.ForestLeafBottleneckBound

/-! An actual inner event boundary is strictly below every global query from
its block to a different retained global terminal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest outerSeparateSteps buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)


theorem outerGlobalClassForest_inner_event_separated
    (boundary : OuterInnerEvent p index parts terminals.trees)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=boundary.original.1)
    (v : Fin (terminals.partition.size+G.n))
    (different : outerGlobalJoinIndex terminals (.inl (.ord ox))≠v) :
    (boundary.lower : WithTop ℝ)<
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
        (outerGlobalJoinIndex terminals (.inl (.ord ox))) v).val := by
  let source := (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val
  let out := (buildClassedJoinForest source).val
  let u := outerGlobalJoinIndex terminals (.inl (.ord ox))
  rw [KruskalMergeIndex.query_val]
  apply forestBottleneck_gt_of_leaf_parents out.index.forest out.index.height out.index.leaf
    (buildClassedJoinForest_height_parent source) u v
    (fun h => different (buildClassedJoinForest_leaf_injective source h))
    (buildClassedJoinForest_leaf_is_leaf source u) boundary.lower
  intro q hp
  have hcanonical : boundary.original.2.edge∈(blockMST (outerRadialParams D cert hmst) boundary.original.1).edges := by
    change boundary.original.2.edge∈(buildMST
      (blockMultigraph (outerRadialParams D cert hmst) boundary.original.1)
      (blockMultigraph_connected _ _) (blockSize_pos _ _)).val.edges
    rw [←(terminals.trees boundary.original.1).tree_eq,
      ←(terminals.trees boundary.original.1).selected_spec]
    exact List.mem_toFinset.mpr boundary.original.2.selected
  have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) boundary.original.1 _ hcanonical
  have hblock := outerGlobalClassForest_parent_block_edges_lt terminals threshold hthreshold cuts hcuts
    boundary.original.1 boundary.original.2.unaligned hns ox hxB q hp boundary.original.2.edge
  have hlower := boundary.lower_le
  rw [boundary.original.2.weight_eq] at hlower
  exact hlower.trans_lt hblock

end SSSP.Outer
