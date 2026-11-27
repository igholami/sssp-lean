import SSSP.Routing.RetainedDijkstraDistanceInvariant

/-! At exhaustion the actual finite/absent label columns denote precisely
all shortest distances, including infinity in unreachable components. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem unreached_of_empty_unsettled {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (invariant : state.QueueInvariant)
    (empty : state.heap.sizeWord=0) (vertex : Fin n) (notProcessed : settled state vertex=false) :
    (readRetainedScalar state.reached state.reachedOwned vertex).val=false :=by
  have noEntries : state.heap.logicalView.entries=[] :=by
    apply List.length_eq_zero_iff.mp
    change (FibTree.entriesList state.heap.logicalView.roots).length=0
    rw [FibTree.entriesList_length]
    exact state.heap.logicalView_size.trans empty
  apply Bool.eq_false_of_not_eq_true
  intro reached
  have member:=(invariant.membership vertex).mpr ⟨reached,notProcessed⟩
  simpa only [noEntries,List.map_nil,List.not_mem_nil] using member

 theorem exhausted_labels_exact {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (source : Fin G.n)
    (state : RetainedDijkstraState capacity G.n live) (invariant : DistanceInvariant G source state)
    (empty : state.heap.sizeWord=0) : ∀vertex,label state vertex=G.dist source vertex :=by
  have absent (vertex : Fin G.n) (notProcessed : settled state vertex=false) : label state vertex=⊤ :=
    label_of_unreached state vertex (unreached_of_empty_unsettled state invariant.queue empty vertex notProcessed)
  intro vertex
  cases processed : settled state vertex
  · rw [absent vertex processed]
    apply Eq.symm
    apply (G.dist_eq_top_iff source vertex).mpr
    intro reachable
    obtain ⟨distance,same,_,⟨path,length⟩,_⟩:=G.dist_eq_coe_of_reachable reachable
    have crossing:=dijkstra_walk_crossing G ⊤ (label state) (settled state) path
      (fun u _ marked e incident _=>invariant.frontier u marked e incident) le_top processed
    obtain ⟨other,notProcessed,bound⟩:=crossing
    rw [absent other notProcessed,invariant.source_zero,length] at bound
    simpa only [WithTop.coe_zero,zero_add,WithTop.top_le_iff,WithTop.coe_ne_top] using bound
  · exact invariant.exact_settled vertex processed

end SSSP.Routing.DijkstraAnalysis
