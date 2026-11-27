import SSSP.Outer.TreeEdgeWeights
import SSSP.Primitives.StoredTreeRooting

/-! Root the retained selected-edge list and copy its edge weights. Both the
parent and depth arrays come from actual traversal, never semantic selectors. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

 theorem scanSelectedTreeWeights_correct {G : Multigraph} (tree : SpanningTree G) (root : Fin G.n)
    (edges : List (Fin G.m)) (selected : edges.toFinset=tree.edges) :
    (scanTreeEdgeWeights G (treeParent tree root) edges).val=canonicalParentWeight tree root := by
  have hmem : ∀e,e∈edges ↔ e∈tree.edges := by intro e;rw [←selected,List.mem_toFinset]
  funext v
  by_cases hvr : v=root
  · subst v
    have hroot : treeParent tree root root=none := (treeParent_eq_none_iff tree root root).mpr rfl
    have ht : (scanTreeEdgeWeights G (treeParent tree root) edges).val root=0 := by
      apply scanTreeEdgeWeights_untouched
      intro e _ hh
      obtain ⟨p,hp,_⟩ := orientedTreeTarget_spec G (treeParent tree root) e root hh
      rw [hroot] at hp
      cases hp
    rw [ht]
    unfold canonicalParentWeight treeParentEdge
    rw [treePath_self]
  · have hsome : (treeParent tree root v).isSome := by
      cases hp : treeParent tree root v with
      | none => exact False.elim (hvr ((treeParent_eq_none_iff tree root v).mp hp))
      | some p => trivial
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨e,he,hstep,_,_,_⟩ := treeParent_some_spec tree root v p hp
    apply scanTreeEdgeWeights_hit
    · intro f hf htarget
      obtain ⟨q,hq,hfstep⟩ := orientedTreeTarget_spec G (treeParent tree root) f v htarget
      exact (canonicalParentWeight_eq_of_treeEdge tree root v q f hq ((hmem f).mp hf) hfstep).symm
    · refine ⟨e,(hmem e).mpr he,?_⟩
      apply orientedTreeTarget_of_parent G (treeParent tree root) (rootedOfTree tree root).depth
      · intro z q hz
        have hh := (rootedOfTree tree root).depth_parent z q hz
        omega
      · exact hp
      · exact hstep

noncomputable def buildStoredRootedWeightedTree {G : Multigraph} (tree : SpanningTree G) (root : Fin G.n)
    (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=tree.edges) :
    Comp (RootedWeightedTree tree root) := by
  let rooted := buildStoredRootedTree tree root edges nodup selected
  let weights := scanTreeEdgeWeights G rooted.val.val.parent edges
  have hweights : weights.val=canonicalParentWeight tree root := by
    change (scanTreeEdgeWeights G rooted.val.val.parent edges).val=_
    rw [rooted.val.property]
    exact scanSelectedTreeWeights_correct tree root edges selected
  exact {
    val := ⟨rooted.val.val,rooted.val.property,weights.val,hweights⟩
    trace := rooted.trace++weights.trace }

 theorem buildStoredRootedWeightedTree_cost {G : Multigraph} (tree : SpanningTree G) (root : Fin G.n)
    (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=tree.edges) :
    (buildStoredRootedWeightedTree tree root edges nodup selected).cost≤78*G.n+3 := by
  have hr := buildStoredRootedTree_cost tree root edges nodup selected
  have hw := scanTreeEdgeWeights_cost G (buildStoredRootedTree tree root edges nodup selected).val.val.parent edges
  have hlen : edges.length=tree.edges.card := by rw [←selected,List.toFinset_card_of_nodup nodup]
  have hn : 1≤G.n := by have hh := root.isLt;omega
  have hc := tree.card_edges hn
  unfold buildStoredRootedWeightedTree
  simp only [Comp.cost,List.length_append]
  change (buildStoredRootedTree tree root edges nodup selected).cost+
    (scanTreeEdgeWeights G (buildStoredRootedTree tree root edges nodup selected).val.val.parent edges).cost≤_
  omega

end SSSP.Outer
