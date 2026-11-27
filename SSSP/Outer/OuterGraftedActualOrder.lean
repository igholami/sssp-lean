import SSSP.Outer.OuterGraftAttachmentBound

/-! Unconditional strict height order of the actual final outer forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_parent_strict :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,∀u v,out.expansion.result.forest.parent u=some v →
      out.expansion.result.height u<out.expansion.result.height v := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,∀u v,_
  intro out
  apply out.parent_strict
  · exact buildClassedJoinForest_leaf_injective source
  · exact buildClassedJoinForest_leaf_is_leaf source
  · exact buildClassedJoinForest_height_parent source
  · exact buildClassedJoinForest_parent_positive source
  · exact outerGraftedForest_attachment_bound threshold hthreshold cuts hcuts out

theorem outerGraftedForest_parent_positive :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,∀u v,out.expansion.result.forest.parent u=some v →
      0<out.expansion.result.height v := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,∀u v,_
  intro out
  apply out.expansion.result.parent_height_positive
  apply out.expansion.flattened.parent_height_positive
  exact out.expansion_parent_positive (buildClassedJoinForest_leaf_injective source)
    (buildClassedJoinForest_leaf_is_leaf source) (buildClassedJoinForest_parent_positive source)

end SSSP.Outer
