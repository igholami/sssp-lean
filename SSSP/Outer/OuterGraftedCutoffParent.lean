import SSSP.Outer.OuterGlobalCutoffQuery
import SSSP.Outer.OuterInnerCutoffSingleton
import SSSP.Outer.OuterGraftedBottleneckCases
import SSSP.Outer.OuterGraftedForestShape
import SSSP.Primitives.TerminalPrunedParentWitness

/-! The actual final parent of every ordinary part lies above its block's
computed cutoff. No operation count or hierarchy conclusion is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
  buildOuterInnerForest buildOuterPrunedInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_cutoff_le_parent
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (u : Fin parts.size)
    (hxu : parts.part (index (.ord ox))=u) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,∀par,
      out.expansion.result.forest.parent (out.expansion.result.terminalLeaf u)=some par →
        p.inputs.cutoff B≤out.expansion.result.height par := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,∀par,_ → _
  intro out par hp
  have hinj : Function.Injective global.forest.index.leaf := buildClassedJoinForest_leaf_injective source
  have hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t) :=
    buildClassedJoinForest_leaf_is_leaf source
  obtain ⟨v,hne,hlca⟩ := out.expansion.result.leaf_parent_witness
    (out.terminal_injective hinj) (out.terminal_leaf hinj hleaf) u par hp
  have hpair : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf u v=(out.expansion.result.height par : WithTop ℝ) := by
    simp only [forestBottleneckValue,hlca]
  apply le_of_not_gt
  intro hlt
  have hquery : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
      out.expansion.result.terminalLeaf u v<(p.inputs.cutoff B : WithTop ℝ) := by
    rw [hpair]
    exact WithTop.coe_lt_coe.mpr hlt
  by_cases same : global.terminals.partition.part u=global.terminals.partition.part v
  · rw [out.inner_bottleneck_value hinj hleaf u v same,
      OuterPrunedInnerForest.bottleneck p index parts global.terminals.trees out.inner u v] at hquery
    have hsource : out.inner.source=(buildOuterInnerForest p index parts global.terminals.trees).val := by
      rw [out.inner_eq]
      exact buildOuterPrunedInnerForest_source global.terminals
    rw [hsource] at hquery
    have hpath := (buildOuterInnerForest_strict_threshold global.terminals u v (p.inputs.cutoff B)
      (outerStoredCutoff_pos p B hns)).mp hquery
    have hanchor : global.terminals.partition.part u=global.terminals.stateTerminal (index (.ord ox)) := by
      change global.terminals.partition.part u=global.terminals.partition.part (parts.part (index (.ord ox)))
      rw [hxu]
    exact hne (outerInner_records_below_cutoff_singleton global.terminals
      (buildOuterInnerForest p index parts global.terminals.trees).val B ox hxB u v hanchor hpath)
  · rw [out.cross_bottleneck_value hinj hleaf u v same] at hquery
    have hsourceID : global.terminals.stateTerminal (index (.ord ox))=global.terminals.partition.part u := by
      change global.terminals.partition.part (parts.part (index (.ord ox)))=global.terminals.partition.part u
      rw [hxu]
    have hdiff : global.terminals.stateTerminal (index (.ord ox))≠global.terminals.partition.part v := by
      rw [hsourceID]
      exact same
    have hbound := outerGlobalClassForest_cutoff_query_lower global.terminals threshold hthreshold cuts hcuts
      B hns ox hxB v hdiff
    change (p.inputs.cutoff B : WithTop ℝ)≤(global.forest.index.query
      (Fin.castAdd G.n (global.terminals.stateTerminal (index (.ord ox))))
      (Fin.castAdd G.n (global.terminals.partition.part v))).val at hbound
    rw [hsourceID] at hbound
    exact (not_lt_of_ge hbound) hquery

end SSSP.Outer
