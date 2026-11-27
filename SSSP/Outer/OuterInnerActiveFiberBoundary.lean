import SSSP.Outer.OuterGlobalPartFibers
import SSSP.Outer.OuterGlobalBoundaryFibers
import SSSP.Outer.OuterInnerFullGroupThreshold

/-! Every active global fiber has its whole actual inner forest strictly
below the lower global class boundary. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterPrunedInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

private theorem gridBase_cast {A B : DoublingGrid} (h : A=B) (i : Fin B.len) :
    A.base (Fin.cast (congrArg DoublingGrid.len h).symm i)=B.base i := by cases h;rfl

theorem outerInner_active_fiber_bottleneck (i : Fin p.support.grid.len)
    (x : AugState D cert hmst) (u v : Fin parts.size) (hxu : parts.part (index x)=u)
    (active : IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs)
      (2*p.support.grid.base i) x)
    (same : terminals.partition.part u=terminals.partition.part v) :
    let inner := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    forestBottleneckValue inner.result.forest inner.result.height inner.result.terminalLeaf u v<
      (p.support.grid.base i : WithTop ℝ) := by
  let inner := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change forestBottleneckValue inner.result.forest inner.result.height inner.result.terminalLeaf u v<_
  rcases outerGlobal_parts_same_or_unaligned terminals u v same with heq|⟨B,ox,oy,hns,hal,hoxu,hoyv,hxB,hyB⟩
  · subst v
    have hz : inner.result.height (inner.result.terminalLeaf u)=0 := buildOuterPrunedInnerForest_leaf_zero terminals u
    simp only [forestBottleneckValue,inner.result.forest.lca_self]
    rw [hz]
    exact WithTop.coe_lt_coe.mpr (p.support.grid.base_pos i)
  · let ctx := mkOuterGridCtxOf D cert hmst p.inputs
    have hproject : outerGlobalJoinIndex terminals (.inl x)=outerGlobalJoinIndex terminals (.inl (.ord ox)) := by
      change Fin.castAdd G.n (terminals.partition.part (parts.part (index x)))=
        Fin.castAdd G.n (terminals.partition.part (parts.part (index (.ord ox))))
      rw [hxu,hoxu]
    have hact := (outerGlobalJoinIndex_active_fiber terminals (2*p.support.grid.base i)
      (by linarith [p.support.grid.base_pos i]) (.inl x) (.inl (.ord ox)) active hproject).1
    change IsOuterGlobActive D cert hmst ctx (2*p.support.grid.base i) (.ord ox) at hact
    have hgrid : ctx.globGrid=p.support.grid := p.grid_eq
    let j : Fin ctx.globGrid.len := Fin.cast (congrArg DoublingGrid.len hgrid).symm i
    have hbase : ctx.globGrid.base j=p.support.grid.base i := gridBase_cast hgrid i
    have hn : ¬ctx.blkAligned B := by
      change ¬p.inputs.aligned B=true
      rw [hal]
      decide
    have hb := (outerActive_block_lower_boundary ctx B hns ox hxB j (by
      simpa only [hbase] using hact)).2 hn
    have below : ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e<p.support.grid.base i := by
      simpa only [hbase] using hb
    have hanchor : terminals.partition.part u=terminals.stateTerminal (index (.ord ox)) := by
      change terminals.partition.part u=terminals.partition.part (parts.part (index (.ord ox)))
      rw [hoxu]
    have hpath := outerInner_group_record_threshold terminals inner.source B ox hxB u v hanchor same
      (p.support.grid.base i) below
    exact (buildOuterPrunedInnerForest_strict_threshold terminals u v (p.support.grid.base i)
      (p.support.grid.base_pos i)).mpr hpath

end SSSP.Outer
