import SSSP.Outer.StoredMacroFreeWeightedReverse
import SSSP.Outer.EmbeddedBlockTree

/-! Forward/reverse sweeps share the same returned undirected block MSTs.
Reversal changes the erased adjacency certificate, not the tree arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data) {region : Fin data.size → Prop}

noncomputable def storedReverseEmbeddedBlockTree
    (tree : EmbeddedBlockTree (storedMacroFreeWeightedGraph network) region) :
    EmbeddedBlockTree (storedReverseMacroFreeWeightedGraph network) region where
  graph := tree.graph
  tree := tree.tree
  isMST := tree.isMST
  root := tree.root
  rooted := tree.rooted
  embed := tree.embed
  injective := tree.injective
  range_iff := tree.range_iff
  local_arc := by
    intro i j e he
    exact (storedReverseMacroFreeWeightedGraph_transpose network _ _ _).mpr
      (tree.local_arc j i e (tree.graph.edgeStep_symm he))
  internal_arc := by
    intro u v w hu hv he hne
    have he' := (storedReverseMacroFreeWeightedGraph_transpose network u v w).mp he
    obtain ⟨i,j,e,hi,hj,hstep,hw⟩ := tree.internal_arc v u w hv hu he' (Ne.symm hne)
    exact ⟨j,i,e,hj,hi,tree.graph.edgeStep_symm hstep,hw⟩
end SSSP.Outer
