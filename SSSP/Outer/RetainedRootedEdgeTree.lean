import SSSP.Outer.TreeParentEdges
import SSSP.Primitives.StoredTreeRooting
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical
private theorem selected_edge_unique {G : Multigraph} (T : SpanningTree G)
    (x y : Fin G.n) (hxy : x ≠ y) (e f : Fin G.m)
    (he : e ∈ T.edges) (hf : f ∈ T.edges) (hse : G.EdgeStep x y e) (hsf : G.EdgeStep x y f) : e = f := by
  have hne : (Multigraph.Walk.cons e hse (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support, List.nodup_cons, List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have hnf : (Multigraph.Walk.cons f hsf (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support, List.nodup_cons, List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have h1 := treePath_unique T (.cons e hse (.nil y)) hne ⟨he,trivial⟩
  have h2 := treePath_unique T (.cons f hsf (.nil y)) hnf ⟨hf,trivial⟩
  have hh := congrArg (Multigraph.Walk.edgeList G) (h1.trans h2.symm)
  simpa only [Multigraph.Walk.edgeList, List.cons.injEq, and_true] using hh

theorem scanRetainedTreeParentEdges_correct {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
 (edges : List (Fin G.m)) (selected : edges.toFinset=T.edges) :
    (scanTreeParentEdges G (treeParent T root) edges).val = treeParentEdge T root := by
  classical
  have hmem : ∀e,e∈edges ↔e∈T.edges := by intro e;rw [←selected,List.mem_toFinset]
  funext v
  by_cases hvr : v = root
  · subst v
    have hroot : treeParent T root root = none := (treeParent_eq_none_iff T root root).mpr rfl
    have ht : (scanTreeParentEdges G (treeParent T root) edges).val root = none := by
      apply scanTreeParentEdges_untouched
      intro e he hh
      obtain ⟨p,hp,_⟩ := orientedTreeTarget_spec G (treeParent T root) e root hh
      rw [hroot] at hp
      cases hp
    rw [ht]
    unfold treeParentEdge
    rw [treePath_self]
  · have hsome : (treeParent T root v).isSome := by
      cases hp : treeParent T root v with
      | none => exact False.elim (hvr ((treeParent_eq_none_iff T root v).mp hp))
      | some p => trivial
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨e,he,hstep,hedge,_,_⟩ := treeParent_some_spec T root v p hp
    have hne : v ≠ p := by
      intro h
      subst p
      have hh := (rootedOfTree T root).depth_parent v v hp
      omega
    apply scanTreeParentEdges_hit
    · intro f hf htarget
      obtain ⟨q,hq,hfstep⟩ := orientedTreeTarget_spec G (treeParent T root) f v htarget
      have hqp : q = p := Option.some.inj (hq.symm.trans hp)
      subst q
      have hfe := selected_edge_unique T v p hne f e ((hmem f).mp hf) he hfstep hstep
      subst f
      exact hedge.symm
    · refine ⟨e,(hmem e).mpr he,?_⟩
      apply orientedTreeTarget_of_parent G (treeParent T root) (rootedOfTree T root).depth
      · intro z q hz
        have hh := (rootedOfTree T root).depth_parent z q hz
        omega
      · exact hp
      · exact hstep


noncomputable def buildRetainedRootedEdgeTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 Comp (RootedEdgeTree T root) := by
 let rooted := buildStoredRootedTree T root edges nodup selected
 let parents := scanTreeParentEdges G rooted.val.val.parent edges
 have hp : parents.val=treeParentEdge T root := by
  dsimp only [parents]
  rw [rooted.val.property]
  exact scanRetainedTreeParentEdges_correct T root edges selected
 exact { val := ⟨rooted.val.val,rooted.val.property,parents.val,hp⟩
         trace := rooted.trace++parents.trace }

theorem buildRetainedRootedEdgeTree_cost {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedRootedEdgeTree T root edges nodup selected).cost≤78*G.n+3 := by
 have hr := buildStoredRootedTree_cost T root edges nodup selected
 have hp := scanTreeParentEdges_cost G (buildStoredRootedTree T root edges nodup selected).val.val.parent edges
 have hl : edges.length=T.edges.card := by rw [←selected,List.toFinset_card_of_nodup nodup]
 have hn : 1≤G.n := by have hh:=root.isLt;omega
 have hc:=T.card_edges hn
 unfold buildRetainedRootedEdgeTree
 simp only [Comp.cost,List.length_append]
 change (buildStoredRootedTree T root edges nodup selected).cost+
  (scanTreeParentEdges G (buildStoredRootedTree T root edges nodup selected).val.val.parent edges).cost≤_
 omega
end SSSP.Outer
