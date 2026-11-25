import SSSP.Local.OwnerCorridorConstruction
import SSSP.Local.OwnerRetainedEdges
import SSSP.Local.OwnerForestLabeling

/-! Actual owner assignment from the constructed corridor cuts. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

structure OwnerAssignmentData (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) where
  corridors : OwnerCorridorData G T b
  cutList : List (Fin G.m)
  cutList_nodup : cutList.Nodup
  cutList_spec : cutList.toFinset = cutEdgeSet G T (pivotSetA G T b)
  retained : List (Fin G.m)
  retained_spec : retained.toFinset = ownerEdgeSet G T (pivotSetA G T b)
  retained_nodup : retained.Nodup
  parent : Fin G.n → Option (Fin G.n)
  root_pivot : ∀ v, parent v = none → v ∈ pivotSetA G T b
  parent_step : ∀ v p, parent v = some p → ∃ e ∈ retained, G.toMultigraph.EdgeStep v p e
  acyclic : ∃ rank : Fin G.n → ℕ, ∀ v p, parent v = some p → rank p < rank v
  owner : Fin G.n → Fin G.n
  owner_spec : owner = ownerOf G T b

noncomputable def buildOwnerPivotList {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (C : OwnerCorridorData G T b) :
    Comp {xs : List (Fin G.n) // xs.Nodup ∧ ∀ v, v ∈ xs ↔ v ∈ pivotSetA G T b} := by
  let run := collectSeparatorMarks C.pivot (List.finRange G.n)
  have hv := collectSeparatorMarks_val C.pivot (List.finRange G.n)
  exact {val := ⟨run.val, by rw [hv]; exact (List.nodup_finRange G.n).filter _, by
    intro v
    rw [hv]
    simp only [List.mem_filter,List.mem_finRange,true_and]
    exact C.pivot_spec v⟩,trace := run.trace}

noncomputable def buildOwnerAssignmentData (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    Comp (OwnerAssignmentData G T b) :=
  Comp.bind (buildOwnerCorridors G T b) fun C =>
    have hcuts : ∀ e ∈ C.cuts, e ∈ T.edges := by
      intro e he
      apply cutEdgeSet_subset G T (pivotSetA G T b)
      rw [← C.cuts_spec]
      exact List.mem_toFinset.mpr he
    Comp.bind (buildOwnerTreePartition T C.root C.rooted C.cuts hcuts) fun edges =>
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

private theorem assignment_bind_bound {α β : Type} (c : Comp α) (f : α → Comp β)
    (a d : ℕ) (hc : c.cost ≤ a) (hf : ∀ x, (f x).cost ≤ d) :
    (Comp.bind c f).cost ≤ a + d := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add hc (hf c.val)

theorem buildOwnerAssignmentData_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildOwnerAssignmentData G T b).cost ≤ 590 * G.n + 51 := by
  unfold buildOwnerAssignmentData
  refine (assignment_bind_bound _ _ (500 * G.n + 50) (90 * G.n + 1)
    (buildOwnerCorridors_cost G T b) ?_).trans (by omega)
  intro C
  dsimp only
  refine (assignment_bind_bound _ _ (21 * G.n) (69 * G.n + 1) ?_ ?_).trans (by omega)
  · have hc := buildOwnerTreePartition_cost T C.root C.rooted C.cuts
      (fun e he => cutEdgeSet_subset G T (pivotSetA G T b)
        (C.cuts_spec ▸ List.mem_toFinset.mpr he))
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
    refine (assignment_bind_bound _ _ (21 * G.n) (48 * G.n + 1) ?_ ?_).trans (by omega)
    · have hc := buildEdgeSearchNetwork_cost G.toMultigraph edges.retained
      omega
    · intro network
      refine (assignment_bind_bound _ _ (3 * G.n) (45 * G.n + 1) ?_ ?_).trans (by omega)
      · change (collectSeparatorMarks C.pivot (List.finRange G.n)).cost ≤ _
        simpa only [List.length_finRange] using collectSeparatorMarks_cost C.pivot (List.finRange G.n)
      · intro seeds
        have hseeds : seeds.val.length ≤ G.n := by
          simpa only [Fintype.card_fin] using seeds.property.1.length_le_card
        refine (assignment_bind_bound _ _ (19 * G.n) (26 * G.n + 1) ?_ ?_).trans (by omega)
        · change (seededForest network.graph seeds.val).cost ≤ _
          have hc := (seededForest_spec network.graph seeds.val).2.2.2.2.2.2
          change (seededForest network.graph seeds.val).cost ≤
            8 * G.n + seeds.val.length + 5 * (2 * edges.retained.length) at hc
          omega
        · intro data
          exact propagateSeededParents_cost data

end SSSP.Local
