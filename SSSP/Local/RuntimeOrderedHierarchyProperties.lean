import SSSP.Local.RuntimeOrderedHierarchy

/-! Public certificate views of the actual assembled local hierarchy. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Local.RuntimePrunedLocalForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)
  (graph : ConstructedRuntimeStateGraph (localRadialParams G T D)
    output.source.source.source.source.computed.prepared)

 theorem assembleRuntimeOrderedHierarchy_c0_eq :
    (output.assembleRuntimeOrderedHierarchy graph).val.val.c0=2 := by rfl

 theorem assembleRuntimeOrderedHierarchy_isAnc_root :
    let H := (output.assembleRuntimeOrderedHierarchy graph).val.val
    ∀r a : Fin H.K,H.parent r=none → H.isAnc a r → a=r := by
  intro H r a hroot ha
  change output.result.forest.parent r=none at hroot
  change output.result.forest.IsAncestor a r at ha
  obtain ⟨t,_,he⟩ := (output.result.forest.isAncestor_iff_ancestorUp a r).mp ha
  exact he.symm.trans (output.result.forest.ancestorUp_root hroot t)

 theorem assembleRuntimeOrderedHierarchy_size :
    (output.assembleRuntimeOrderedHierarchy graph).val.val.K≤
      2*output.source.source.source.source.computed.prepared.packing.arrays.inverse.size :=
  (output.assembleRuntimeOrderedHierarchy graph).val.property
end SSSP.Local.RuntimePrunedLocalForest
