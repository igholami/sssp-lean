import SSSP.Outer.OuterGraftedBottleneckCases
import SSSP.Outer.OuterInnerPositiveQueryEvent
import SSSP.Outer.OuterPrunedInnerOrder
import SSSP.Local.ClassedJoinForestQueryClass

/-! Every positive final bottleneck is either an actual emitted inner event
height or an actual global grid class, according to its retained terminal IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
  buildOuterPrunedInnerForest buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_inner_query_origin :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (u v : Fin parts.size) (H : ℝ),0<H →
      global.terminals.partition.part u=global.terminals.partition.part v →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
        (H : WithTop ℝ) →
      ∃e∈(buildOuterInnerForest p index parts global.terminals.trees).val.stream.events,e.lower=H ∧
        global.terminals.partition.part e.original.2.source=global.terminals.partition.part u := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (u v : Fin parts.size) (H : ℝ),_ → _ → _ → _
  intro out u v H hH same hvalue
  have hinner := out.inner_bottleneck_value (buildClassedJoinForest_leaf_injective source)
    (buildClassedJoinForest_leaf_is_leaf source) u v same
  rw [hinner,OuterPrunedInnerForest.bottleneck p index parts global.terminals.trees out.inner u v] at hvalue
  have hsource : out.inner.source=(buildOuterInnerForest p index parts global.terminals.trees).val := by
    rw [out.inner_eq]
    exact buildOuterPrunedInnerForest_source global.terminals
  rw [hsource] at hvalue
  exact buildOuterInnerForest_positive_query_event global.terminals u v H hH hvalue

theorem outerGraftedForest_cross_query_class :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (u v : Fin parts.size) (H : ℝ),0<H →
      global.terminals.partition.part u≠global.terminals.partition.part v →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
        (H : WithTop ℝ) → ∃i : Fin p.support.grid.len,p.support.grid.base i=H := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (u v : Fin parts.size) (H : ℝ),_ → _ → _ → _
  intro out u v H hH different hvalue
  have hcross := out.cross_bottleneck_value (buildClassedJoinForest_leaf_injective source)
    (buildClassedJoinForest_leaf_is_leaf source) u v different
  rw [hcross] at hvalue
  exact buildClassedJoinForest_positive_query_class source
    (Fin.castAdd G.n (global.terminals.partition.part u)) (Fin.castAdd G.n (global.terminals.partition.part v)) H hH hvalue

end SSSP.Outer
