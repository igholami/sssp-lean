import SSSP.Primitives.EdgeSearchNetwork
import SSSP.Primitives.ParentDepthConstruction

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Outer SSSP.Local

noncomputable def storedTreeNetwork {G : Multigraph} (T : SpanningTree G)
    (edges : List (Fin G.m)) (hnd : edges.Nodup) (he : edges.toFinset = T.edges)
    (data : EdgeSearchNetwork G edges) : TreeSearchNetwork T where
  adj := data.adj
  adj_mem := by
    intro u v
    rw [data.adj_mem]
    simp only [← he,List.mem_toFinset]
  adj_size := by
    have hl : edges.length = T.edges.card := by
      rw [← he,List.toFinset_card_of_nodup hnd]
    simpa only [hl] using data.adj_size

/-- Root a retained list of selected edge IDs, then compute the depth array
by actual parent-first word operations. No spanning-tree edge enumeration
or semantic depth read is performed by this constructor. -/
noncomputable def buildStoredRootedTree {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (edges : List (Fin G.m)) (hnd : edges.Nodup)
    (he : edges.toFinset = T.edges) :
    Comp {forest : RootedTree G.n // forest = rootedOfTree T root} := by
  let prepared := buildEdgeSearchNetwork G edges
  let network := storedTreeNetwork T edges hnd he prepared.val
  let search := bfs network.graph root
  have hp : search.val.parent = (rootedOfTree T root).parent := network.bfs_parent_eq root
  let rank := (rootedOfTree T root).depth
  have hbefore : ∀ v p, search.val.parent v = some p → rank p < rank v := by
    intro v p h
    rw [hp] at h
    have hh := (rootedOfTree T root).depth_parent v p h
    dsimp only [rank]
    omega
  let depths := buildParentDepths search.val.parent rank hbefore
  have hd : depths.val = (rootedOfTree T root).depth := by
    apply buildParentDepths_correct
    intro v
    rw [hp]
    cases h : (rootedOfTree T root).parent v with
    | none => exact (rootedOfTree T root).depth_root v h
    | some p => exact (rootedOfTree T root).depth_parent v p h
  let actual : RootedTree G.n := {
    parent := search.val.parent
    depth := depths.val
    depth_root := by rw [hp,hd]; exact (rootedOfTree T root).depth_root
    depth_parent := by rw [hp,hd]; exact (rootedOfTree T root).depth_parent }
  have ha : actual = rootedOfTree T root := by
    have same : ∀ F H : RootedTree G.n, F.parent = H.parent → F.depth = H.depth → F = H := by
      intro F H h1 h2
      cases F
      cases H
      cases h1
      cases h2
      rfl
    exact same actual _ hp hd
  exact {val := ⟨actual,ha⟩,trace := prepared.trace ++ search.trace ++ depths.trace}

theorem buildStoredRootedTree_cost {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (edges : List (Fin G.m)) (hnd : edges.Nodup)
    (he : edges.toFinset = T.edges) :
    (buildStoredRootedTree T root edges hnd he).cost ≤ 66*G.n+3 := by
  let prepared := buildEdgeSearchNetwork G edges
  let network := storedTreeNetwork T edges hnd he prepared.val
  let search := bfs network.graph root
  have hn : 1 ≤ G.n := by have h := root.isLt; omega
  have hc := T.card_edges hn
  have hl : edges.length = T.edges.card := by
    rw [← he,List.toFinset_card_of_nodup hnd]
  have hp := buildEdgeSearchNetwork_cost G edges
  have hb := bfs_cost_le network.graph root
  change search.cost ≤ 8*G.n+5*(2*T.edges.card)+2 at hb
  have hd : ∀ (rank : Fin G.n → ℕ)
      (hrank : ∀ v p, search.val.parent v = some p → rank p < rank v),
      (buildParentDepths search.val.parent rank hrank).cost ≤ 27*G.n+1 :=
    fun rank hrank => buildParentDepths_cost search.val.parent rank hrank
  unfold buildStoredRootedTree
  simp only [Comp.cost,List.length_append]
  change prepared.cost+search.cost+_ ≤ _
  have hp' : prepared.cost ≤ 4*G.n+17*edges.length := hp
  rw [hl] at hp'
  have hbefore : ∀ v p, search.val.parent v = some p →
      (rootedOfTree T root).depth p < (rootedOfTree T root).depth v := by
    intro v p h
    have hp := network.bfs_parent_eq root
    change search.val.parent = treeParent T root at hp
    rw [hp] at h
    have hh := (rootedOfTree T root).depth_parent v p h
    omega
  have hd' := hd (rootedOfTree T root).depth hbefore
  change prepared.cost+search.cost+
    (buildParentDepths search.val.parent (rootedOfTree T root).depth hbefore).cost ≤ _
  omega

end SSSP.Primitives
