import SSSP.Local.OwnerAssignmentConstruction
import SSSP.Local.RetainedOwnerCorridors
import SSSP.Local.RetainedOwnerTreePartition
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
noncomputable def buildRetainedOwnerAssignmentData (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup) (treeSpec : treeEdges.toFinset=T.edges) :
    Comp (OwnerAssignmentData G T b) :=
  Comp.bind (buildRetainedOwnerCorridors G T b treeEdges treeNodup treeSpec) fun C =>
    have hcuts : ∀ e ∈ C.cuts, e ∈ T.edges := by
      intro e he
      apply cutEdgeSet_subset G T (pivotSetA G T b)
      rw [← C.cuts_spec]
      exact List.mem_toFinset.mpr he
    Comp.bind (buildRetainedOwnerTreePartition T C.root C.rooted C.cuts hcuts treeEdges treeNodup treeSpec) fun edges =>
    Comp.bind (buildEdgeSearchNetwork G.toMultigraph edges.retained) fun network =>
    Comp.bind (buildOwnerPivotList C) fun seeds =>
      have he : edges.retained.toFinset = ownerEdgeSet G T (pivotSetA G T b) := by
        rw [edges.retained_spec,C.cuts_spec]
        rfl
      Comp.bind (buildSeededParents network.graph seeds.val
        (ownerForestCover G T b edges.retained he network seeds.val seeds.property.2)) fun data =>
        let run := propagateSeededParents data
        have howner : run.val = ownerOf G T b := by
          apply propagateSeededParents_correct
          · intro s hs
            exact ownerOf_self_of_mem_A G T b ((seeds.property.2 s).mp hs)
          · intro p v hv
            obtain ⟨e,he',hstep⟩ := (network.adj_mem p v).mp hv
            apply (ownerOf_eq_iff_reachable G T b v p).mpr
            apply reachableIn_of_edge (e := e)
            · rw [← he]
              exact List.mem_toFinset.mpr he'
            · exact G.toMultigraph.edgeStep_symm hstep
        {val := {
          corridors := C
          cutList := edges.cutList
          cutList_nodup := edges.cutList_nodup
          cutList_spec := edges.cutList_spec.trans C.cuts_spec
          retained := edges.retained
          retained_spec := he
          retained_nodup := edges.retained_nodup
          parent := data.parent
          root_pivot := fun v hp => (seeds.property.2 v).mp (data.roots v hp)
          parent_step := by
            intro v p hp
            obtain ⟨e,he,hstep⟩ := (network.adj_mem p v).mp (data.acyclic.choose_spec v p hp).1
            exact ⟨e,he,G.toMultigraph.edgeStep_symm hstep⟩
          acyclic := ⟨data.acyclic.choose,fun v p hp => (data.acyclic.choose_spec v p hp).2⟩
          owner := run.val
          owner_spec := howner
        },trace := run.trace}

private theorem retained_assignment_bind_bound {α β : Type} (c : Comp α) (f : α → Comp β)
    (a d : ℕ) (hc : c.cost ≤ a) (hf : ∀ x, (f x).cost ≤ d) :
    (Comp.bind c f).cost ≤ a + d := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add hc (hf c.val)

theorem buildRetainedOwnerAssignmentData_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (treeEdges : List (Fin G.m)) (treeNodup : treeEdges.Nodup) (treeSpec : treeEdges.toFinset=T.edges) :
    (buildRetainedOwnerAssignmentData G T b treeEdges treeNodup treeSpec).cost ≤ 590 * G.n + 51 := by
  unfold buildRetainedOwnerAssignmentData
  refine (retained_assignment_bind_bound _ _ (500 * G.n + 50) (90 * G.n + 1)
    (buildRetainedOwnerCorridors_cost G T b treeEdges treeNodup treeSpec) ?_).trans (by omega)
  intro C
  dsimp only
  refine (retained_assignment_bind_bound _ _ (21 * G.n) (69 * G.n + 1) ?_ ?_).trans (by omega)
  · have hc := buildRetainedOwnerTreePartition_cost T C.root C.rooted C.cuts
      (fun e he => cutEdgeSet_subset G T (pivotSetA G T b)
        (C.cuts_spec ▸ List.mem_toFinset.mpr he)) treeEdges treeNodup treeSpec
    have hl := C.cuts_length
    omega
  · intro edges
    have hlen : edges.retained.length ≤ G.n := by
      have hh : edges.retained.toFinset.card ≤ T.edges.card := by
        rw [edges.retained_spec]
        exact Finset.card_le_card Finset.sdiff_subset
      rw [List.toFinset_card_of_nodup edges.retained_nodup] at hh
      have ht := T.card_edges G.n_pos
      omega
    refine (retained_assignment_bind_bound _ _ (21 * G.n) (48 * G.n + 1) ?_ ?_).trans (by omega)
    · have hc := buildEdgeSearchNetwork_cost G.toMultigraph edges.retained
      omega
    · intro network
      refine (retained_assignment_bind_bound _ _ (3 * G.n) (45 * G.n + 1) ?_ ?_).trans (by omega)
      · change (collectSeparatorMarks C.pivot (List.finRange G.n)).cost ≤ _
        simpa only [List.length_finRange] using collectSeparatorMarks_cost C.pivot (List.finRange G.n)
      · intro seeds
        have hseeds : seeds.val.length ≤ G.n := by
          simpa only [Fintype.card_fin] using seeds.property.1.length_le_card
        refine (retained_assignment_bind_bound _ _ (19 * G.n) (26 * G.n + 1) ?_ ?_).trans (by omega)
        · change (seededForest network.graph seeds.val).cost ≤ _
          have hc := (seededForest_spec network.graph seeds.val).2.2.2.2.2.2
          change (seededForest network.graph seeds.val).cost ≤
            8 * G.n + seeds.val.length + 5 * (2 * edges.retained.length) at hc
          omega
        · intro data
          exact propagateSeededParents_cost data

end SSSP.Local
