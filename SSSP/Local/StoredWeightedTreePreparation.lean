import SSSP.Primitives.StoredTreeRooting
import SSSP.Outer.TreeRootValues

/-! Root and orient a supplied retained MST edge list. No semantic enumeration
of the spanning-tree edge set is used in the computation. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
variable {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
  (edges : List (Fin G.m)) (hnd : edges.Nodup) (he : edges.toFinset=T.edges)

include he in
theorem scanStoredTreeWeights_correct :
    (scanTreeEdgeWeights G (treeParent T root) edges).val=canonicalParentWeight T root := by
  have hmem : ∀e,e∈edges ↔ e∈T.edges := fun e => by rw [←he];exact List.mem_toFinset.symm
  funext v
  by_cases hvr : v=root
  · subst v
    have hroot : treeParent T root root=none := (treeParent_eq_none_iff T root root).mpr rfl
    have hz : (scanTreeEdgeWeights G (treeParent T root) edges).val root=0 := by
      apply scanTreeEdgeWeights_untouched
      intro e _ hh
      obtain ⟨p,hp,_⟩ := orientedTreeTarget_spec G (treeParent T root) e root hh
      rw [hroot] at hp
      cases hp
    rw [hz]
    unfold canonicalParentWeight treeParentEdge
    rw [treePath_self]
  · have hsome : (treeParent T root v).isSome := by
      cases hp : treeParent T root v with
      | none => exact False.elim (hvr ((treeParent_eq_none_iff T root v).mp hp))
      | some p => trivial
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨e,hm,hstep,_,_,_⟩ := treeParent_some_spec T root v p hp
    apply scanTreeEdgeWeights_hit
    · intro f hf ht
      obtain ⟨q,hq,hs⟩ := orientedTreeTarget_spec G (treeParent T root) f v ht
      exact (canonicalParentWeight_eq_of_treeEdge T root v q f hq ((hmem f).mp hf) hs).symm
    · refine ⟨e,(hmem e).mpr hm,?_⟩
      apply orientedTreeTarget_of_parent G (treeParent T root) (rootedOfTree T root).depth
      · intro x y hxy
        have h := (rootedOfTree T root).depth_parent x y hxy
        omega
      · exact hp
      · exact hstep

noncomputable def buildStoredWeightedTree : Comp (RootedWeightedTree T root) := by
  let tree := buildStoredRootedTree T root edges hnd he
  let weights := scanTreeEdgeWeights G tree.val.val.parent edges
  have hw : weights.val=canonicalParentWeight T root := by
    change (scanTreeEdgeWeights G tree.val.val.parent edges).val=_
    rw [tree.val.property]
    exact scanStoredTreeWeights_correct T root edges he
  exact
    { val := ⟨tree.val.val,tree.val.property,weights.val,hw⟩
      trace := tree.trace++weights.trace }

theorem buildStoredWeightedTree_cost :
    (buildStoredWeightedTree T root edges hnd he).cost≤78*G.n+3 := by
  let tree := buildStoredRootedTree T root edges hnd he
  have ht := buildStoredRootedTree_cost T root edges hnd he
  have hw := scanTreeEdgeWeights_cost G tree.val.val.parent edges
  have hn : 1≤G.n := by have h := root.isLt;omega
  have hsize : edges.length=T.edges.card := by rw [←he,List.toFinset_card_of_nodup hnd]
  have hc := T.card_edges hn
  unfold buildStoredWeightedTree
  simp only [Comp.cost,List.length_append]
  change tree.cost+(scanTreeEdgeWeights G tree.val.val.parent edges).cost≤_
  change tree.cost≤66*G.n+3 at ht
  omega

end SSSP.Local
