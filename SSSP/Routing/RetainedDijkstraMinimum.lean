import SSSP.Routing.RetainedDijkstraLabels
import SSSP.Routing.RetainedDijkstraExtractionInvariant
import SSSP.Routing.DijkstraWalkCrossing

/-! Correctness of an actual extracted minimum, using the existing
walk-crossing argument and scalar-column queue invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 theorem extracted_label {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (invariant : state.QueueInvariant)
    (nonempty : state.heap.sizeWord≠0) :
    label state (state.extractReady nonempty).val.2.1=
      ((state.extractReady nonempty).val.1.weight : WithTop ℝ) :=by
  have heap:=(state.extractReady_spec nonempty).2.1
  have entry:=heap.mem_iff.mpr (List.mem_cons_self :
    ((state.extractReady nonempty).val.1,(state.extractReady nonempty).val.2.1)∈
      ((state.extractReady nonempty).val.1,(state.extractReady nonempty).val.2.1)::
        (state.extractReady nonempty).val.2.2.heap.logicalView.entries)
  have reached:=(state.extractReady_wasUnsettled invariant nonempty).1
  rw [label_of_reached state _ reached]
  exact congrArg (fun value : ℝ=>(value : WithTop ℝ)) (invariant.weights _ _ entry).symm

 theorem extracted_le_unsettled {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity n live) (invariant : state.QueueInvariant)
    (nonempty : state.heap.sizeWord≠0) (vertex : Fin n) (unsettled : settled state vertex=false) :
    ((state.extractReady nonempty).val.1.weight : WithTop ℝ)≤label state vertex :=by
  by_cases reached : (readRetainedScalar state.reached state.reachedOwned vertex).val=true
  · have inMap:=(invariant.membership vertex).mpr ⟨reached,unsettled⟩
    obtain ⟨⟨key,atVertex⟩,member,equal⟩:=List.mem_map.mp inMap
    dsimp only at equal
    subst atVertex
    have minimum:=(state.extractReady_spec nonempty).2.2.1 (key,vertex) member
    have realLe : (state.extractReady nonempty).val.1.weight≤key.weight :=by
      change (state.extractReady nonempty).val.1.weight<key.weight ∨
        ((state.extractReady nonempty).val.1.weight=key.weight ∧ _) at minimum
      rcases minimum with strict|⟨equal,_⟩
      · exact le_of_lt strict
      · exact le_of_eq equal
    rw [label_of_reached state vertex reached,←invariant.weights key vertex member]
    exact WithTop.coe_le_coe.mpr realLe
  · rw [label_of_unreached state vertex (Bool.eq_false_of_not_eq_true reached)]
    exact le_top

 theorem extracted_distance {capacity : ℕ} {G : Multigraph} {live : List (ScalarSpan capacity)}
    (state : RetainedDijkstraState capacity G.n live) (invariant : state.QueueInvariant)
    (source : Fin G.n) (nonempty : state.heap.sizeWord≠0)
    (sourceLabel : label state source=(0:ℝ))
    (admissible : ∀vertex,G.dist source vertex≤label state vertex)
    (frontier : ∀vertex,settled state vertex=true→∀edge∈G.adj vertex,
      label state (G.otherEnd vertex edge)≤label state vertex+(G.w edge : WithTop ℝ)) :
    ((state.extractReady nonempty).val.1.weight : WithTop ℝ)=
      G.dist source (state.extractReady nonempty).val.2.1 :=by
  let vertex:=(state.extractReady nonempty).val.2.1
  have lower:=admissible vertex
  rw [extracted_label state invariant nonempty] at lower
  have reachable : G.Reachable source vertex :=by
    by_contra noPath
    rw [(G.dist_eq_top_iff source vertex).mpr noPath] at lower
    simpa only [WithTop.top_le_iff,WithTop.coe_ne_top] using lower
  obtain ⟨distance,same,_,⟨path,length⟩,_⟩:=G.dist_eq_coe_of_reachable reachable
  have wasFalse:=(state.extractReady_wasUnsettled invariant nonempty).2
  have crossing:=dijkstra_walk_crossing G ⊤ (label state) (settled state) path
    (fun u _ processed e incident _=>frontier u processed e incident) (le_top) wasFalse
  obtain ⟨other,notProcessed,bound⟩:=crossing
  have minimum:=extracted_le_unsettled state invariant nonempty other notProcessed
  have upper : ((state.extractReady nonempty).val.1.weight : WithTop ℝ)≤G.dist source vertex :=by
    rw [same]
    simpa only [sourceLabel,length,WithTop.coe_zero,zero_add] using minimum.trans bound
  exact le_antisymm upper lower

end SSSP.Routing.DijkstraAnalysis
