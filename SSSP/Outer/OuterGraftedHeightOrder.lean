import SSSP.Outer.OuterGraftedForest
import SSSP.Outer.OuterPrunedInnerOrder
import SSSP.Primitives.ForestExpansionHeightOrder
import SSSP.Local.HeightFlattenedForestOrder

/-! Order correctness through the implemented outer graft, real-height
suppression, and final terminal pruning. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {global : OuterGlobalClassForest p index parts}
  (out : OuterGraftedForest global)

 theorem OuterGraftedForest.expansion_height_parent
    (hinj : Function.Injective global.forest.index.leaf)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (hbase : ∀u v,global.forest.index.forest.parent u=some v →
      global.forest.index.height u≤global.forest.index.height v)
    (hattach : ∀r v,out.inner.result.forest.parent r=none →
      global.forest.index.forest.parent (out.expansion.labels.owner r)=some v →
      out.inner.result.height r≤global.forest.index.height v) :
    ∀u v,out.expansion.forest.parent u=some v → out.expansion.height u≤out.expansion.height v := by
  rw [out.expansion.forest_eq,out.expansion.height_eq]
  apply buildExpansionHeights_parent_monotone
  · exact OuterGraftedForest.owner_roots_injective global out hinj
  · intro r q hr
    exact OuterGraftedForest.owner_is_leaf global out hleaf r q
  · exact hbase
  · rw [out.inner_eq]
    exact fun u v hp => (buildOuterPrunedInnerForest_parent_strict global.terminals u v hp).le
  · exact hattach

 theorem OuterGraftedForest.expansion_parent_positive
    (hinj : Function.Injective global.forest.index.leaf)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (hbase : ∀u v,global.forest.index.forest.parent u=some v → 0<global.forest.index.height v) :
    ∀u v,out.expansion.forest.parent u=some v → 0<out.expansion.height v := by
  rw [out.expansion.forest_eq,out.expansion.height_eq]
  apply buildExpansionHeights_parent_positive
  · exact OuterGraftedForest.owner_roots_injective global out hinj
  · intro r q hr
    exact OuterGraftedForest.owner_is_leaf global out hleaf r q
  · exact hbase
  · rw [out.inner_eq]
    exact buildOuterPrunedInnerForest_parent_positive global.terminals

 theorem OuterGraftedForest.expansion_leaf_zero
    (hinj : Function.Injective global.forest.index.leaf) (u : Fin parts.size) :
    out.expansion.height (out.expansion.leaf u)=0 := by
  rw [out.expansion.height_eq,out.expansion.leaf_eq,
    buildExpansionHeights_local _ _ _ (OuterGraftedForest.owner_roots_injective global out hinj)]
  rw [out.inner_eq]
  exact buildOuterPrunedInnerForest_leaf_zero global.terminals u

 theorem OuterGraftedForest.parent_strict
    (hinj : Function.Injective global.forest.index.leaf)
    (hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t))
    (hbase : ∀u v,global.forest.index.forest.parent u=some v →
      global.forest.index.height u≤global.forest.index.height v)
    (hpositive : ∀u v,global.forest.index.forest.parent u=some v → 0<global.forest.index.height v)
    (hattach : ∀r v,out.inner.result.forest.parent r=none →
      global.forest.index.forest.parent (out.expansion.labels.owner r)=some v →
      out.inner.result.height r≤global.forest.index.height v) :
    ∀u v,out.expansion.result.forest.parent u=some v →
      out.expansion.result.height u<out.expansion.result.height v :=
  out.expansion.result.flattened_height_parent_lt (out.expansion_height_parent hinj hleaf hbase hattach)
    (out.expansion_leaf_zero hinj) (out.expansion_parent_positive hinj hleaf hpositive)

end SSSP.Outer
