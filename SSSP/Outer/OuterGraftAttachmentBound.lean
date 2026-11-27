import SSSP.Outer.OuterGlobalAttachmentHeight
import SSSP.Outer.OuterInnerFullGroupThreshold
import SSSP.Outer.OuterPrunedInnerOrdinaryWitness
import SSSP.Outer.OuterGraftedHeightOrder

/-! The actual inner-root attachment inequality, derived from emitted global
merges and actual inner component thresholds. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
  buildOuterGlobalTerminals buildOuterPrunedInnerForest buildOuterInnerForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_attachment_bound :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,∀r q,out.inner.result.forest.parent r=none →
      global.forest.index.forest.parent (out.expansion.labels.owner r)=some q →
      out.inner.result.height r≤global.forest.index.height q := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,∀r q,out.inner.result.forest.parent r=none →
      global.forest.index.forest.parent (out.expansion.labels.owner r)=some q → _
  intro out r q hr hp
  have hpositive : 0<global.forest.index.height q := by
    exact buildClassedJoinForest_parent_positive
      (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val _ q hp
  by_cases hz : out.inner.result.height r=0
  · rw [hz]
    exact hpositive.le
  · have hordinary := buildOuterPrunedInnerForest_ordinary_witness global.terminals
    dsimp only at hordinary
    rw [←out.inner_eq] at hordinary
    obtain ⟨B,ox,t,hal,hns,hxB,ht,hids⟩ := hordinary r hz
    have howner : out.expansion.labels.owner r=
        global.forest.index.leaf (outerGlobalJoinIndex global.terminals (.inl (.ord ox))) := by
      rw [out.expansion.labels.descendant r t ht,out.labels_eq t]
      exact congrArg global.forest.index.leaf (congrArg (Fin.castAdd G.n) hids)
    have hp' := hp
    rw [howner] at hp'
    have below := outerGlobalClassForest_parent_block_edges_lt global.terminals threshold hthreshold cuts hcuts
      B hal hns ox hxB q hp'
    have hbound := buildOuterPrunedInnerForest_block_height_le global.terminals B ox hxB
      (global.forest.index.height q) hpositive below
    dsimp only at hbound
    rw [←out.inner_eq] at hbound
    exact hbound r t ht hids

end SSSP.Outer
