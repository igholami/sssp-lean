import SSSP.Local.RuntimeRankDAG
import SSSP.Local.RuntimePhysicalLinks
import SSSP.Primitives.ForestInternalFlags

/-! Assemble OrderedHierarchy from the actual returned dense forest, copied
heights, computed nonterminal flags, projected-arc topological ranks and links. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)
  (graph : ConstructedRuntimeStateGraph (localRadialParams G T D)
    output.source.source.source.source.computed.prepared)

 theorem projectedArc_certificate (e : Fin graph.graph.M) :
    ∃kind,(localRadialParams G T D).HasArc
      (output.source.source.source.source.computed.prepared.packing.index.symm (output.linkStateIndex graph (graph.graph.src e)))
      (output.source.source.source.source.computed.prepared.packing.index.symm (output.linkStateIndex graph (graph.graph.dst e))) kind ∧
        graph.graph.len e=(localRadialParams G T D).arcLen kind := by
  let prepared := output.source.source.source.source.computed.prepared
  refine ⟨prepared.arcs[graph.arcRecord e].2.2,?_,graph.length_eq e⟩
  rw [graph.src_eq,graph.dst_eq]
  simpa only [prepared,linkStateIndex,Equiv.trans_apply,Equiv.symm_apply_apply,Fin.getElem_fin,List.get_eq_getElem] using
    (prepared.arcs_complete _ _ _).mp (List.getElem_mem (graph.arcRecord e).isLt)

noncomputable def assembleRuntimeOrderedHierarchy :
    Comp {H : OrderedHierarchy (reducedStateGraphToOriginal G T graph.graph) //
      H.K≤2*output.source.source.source.source.computed.prepared.packing.arrays.inverse.size} :=
  Comp.bind (buildForestInternalFlags (output.linkLeaf graph)) fun internal=>
  Comp.bind (buildTreeQueries output.result.forest) fun queries=>
  Comp.bind (buildHierarchyRankTable output.result.forest queries output.result.height (output.linkLeaf graph)
    graph.graph.src graph.graph.dst graph.graph.len
    (output.rankGraph_isDAG (output.linkStateIndex graph) queries graph.graph.src graph.graph.dst graph.graph.len
      (output.projectedArc_certificate graph))) fun ranks=>
  by
    let links := output.physicalLinks graph
    let F := output.result.forest
    have hnative : ∀C,internal.val C=true→∀s,output.result.terminalLeaf s≠C := by
      intro C hi s
      have hh := (internal.property C).mp hi ((output.linkStateIndex graph).symm s)
      simpa only [linkLeaf,Equiv.apply_symm_apply] using hh
    have hleafinj : Function.Injective (output.linkLeaf graph) :=
      (output.result.terminalLeaf_injective output.source.source.source.terminal_injective).comp
        (output.linkStateIndex graph).injective
    have hleaf : ∀s u,F.parent u≠some (output.linkLeaf graph s) := by
      intro s u
      exact output.result.terminal_is_leaf
        (output.source.source.flattened.terminal_leaf_preserved output.source.source.source.terminal_is_leaf)
        (output.linkStateIndex graph s) u
    have hdegree : ∀C,internal.val C=true→2≤(Finset.univ.filter fun c=>F.parent c=some C).card := by
      intro C hi
      have he : (children F C).toFinset=Finset.univ.filter (fun c=>F.parent c=some C) := by
        ext c
        simp only [List.mem_toFinset,mem_children_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←he,List.toFinset_card_of_nodup (children_nodup F C)]
      exact output.result.nonterminal_children C (hnative C hi)
    have hanc : ∀u p,F.parent u=some p→∀a,F.IsAncestor a u ↔ a=u ∨ F.IsAncestor a p := by
      intro u p hp a
      constructor
      · intro ha
        by_cases he : a=u
        · exact Or.inl he
        · exact Or.inr (F.isAncestor_of_parent_ne hp ha he)
      · rintro (he|ha)
        · subst a;exact F.isAncestor_refl u
        · exact F.isAncestor_trans ha (F.isAncestor_parent hp)
    let H : OrderedHierarchy (reducedStateGraphToOriginal G T graph.graph) := {
      K:=output.result.size
      parent:=F.parent
      depth:=F.depth
      depth_root:=F.depth_root
      depth_child:=F.depth_parent
      leaf:=output.linkLeaf graph
      leaf_inj:=hleafinj
      leaf_is_leaf:=hleaf
      isInternal:=internal.val
      isInternal_iff:=fun u=>by
        constructor
        · intro hi hrange
          obtain ⟨s,hs⟩ := hrange
          exact (internal.property u).mp hi s hs
        · intro hnot
          apply (internal.property u).mpr
          intro s hs
          exact hnot ⟨s,hs⟩
      internal_deg_ge_two:=hdegree
      height:=output.result.height
      height_pos:=fun C hi=>output.nonterminal_positive C (hnative C hi)
      height_mono:=fun u p _ hp=>output.height_parent u p hp
      c0:=2
      c0_ge_one:=by norm_num
      links:=links.val
      rootRank:=ranks.val
      childRank:=fun _=>ranks.val
      isAnc:=F.IsAncestor
      isAnc_refl:=F.isAncestor_refl
      isAnc_parent:=hanc
      rootOf:=queries.lcaIndex.compRoot
      rootOf_isRoot:=fun v=>by rw [queries.lcaIndex.hcompRoot];exact F.parent_rootOf v
      rootOf_anc:=fun v=>by rw [queries.lcaIndex.hcompRoot];exact F.isAncestor_rootOf v
      root_acyclic:=by
        intro e hne
        change queries.lcaIndex.compRoot (output.linkLeaf graph (graph.graph.src e))≠
          queries.lcaIndex.compRoot (output.linkLeaf graph (graph.graph.dst e)) at hne
        have hn : F.rootOf (output.linkLeaf graph (graph.graph.src e))≠F.rootOf (output.linkLeaf graph (graph.graph.dst e)) := by
          simpa only [queries.lcaIndex.hcompRoot] using hne
        change ranks.val (queries.lcaIndex.compRoot (output.linkLeaf graph (graph.graph.src e)))<
          ranks.val (queries.lcaIndex.compRoot (output.linkLeaf graph (graph.graph.dst e)))
        simpa only [queries.lcaIndex.hcompRoot] using ranks.property e _
          (hierarchyRankProjectionSpec_roots F output.result.height (output.linkLeaf graph) graph.graph.src graph.graph.dst graph.graph.len e hn)
      light_acyclic:=fun C c1 c2 e _ hp1 hp2 hne hs ht hlight=>ranks.property e _
        (hierarchyRankProjectionSpec_light F output.result.height (output.linkLeaf graph) graph.graph.src graph.graph.dst graph.graph.len e C c1 c2 hp1 hp2 hne hs ht hlight)
      children_connected:=fun C hi c1 c2 hp1 hp2=>output.physical_children_connected graph C (hnative C hi) c1 c2 hp1 hp2 }
    exact ⟨⟨H,output.result.size_le⟩,links.trace⟩
end RuntimePrunedLocalForest
end SSSP.Local
