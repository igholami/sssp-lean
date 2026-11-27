import SSSP.Routing.RetainedDijkstraScanDistanceSafety
import SSSP.Routing.RetainedDijkstraDriver
import SSSP.Routing.RetainedDijkstraConstructedIncidences

/-! Restoration of the full shortest-path frontier after the actual extracted
vertex's pointer scan. All graph conditions are ordinary erased certificates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

 def IncidenceCorrect {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G live}
    (incidences : RetainedIncidences input) : Prop :=
    ∀origin : Fin G.n,
      (∀handle∈incidences.buckets.chainFrom (incidences.first origin).val,
        incidenceSourceSpec incidences.handleCount_eq handle=origin) ∧
      (∀edge∈G.adj origin,∃handle∈incidences.buckets.chainFrom (incidences.first origin).val,
        incidenceEdgeSpec incidences.handleCount_eq handle=edge)

 theorem buildRetainedIncidences_correct {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) :
    IncidenceCorrect (buildRetainedIncidences input space).val :=
  buildRetainedIncidences_dijkstra_geometry input space

 theorem scanExtractedVertex_distanceInvariant {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (correct : IncidenceCorrect incidences)
    (source : Fin G.n) (state : RetainedDijkstraState capacity G.n currentLive)
    (invariant : DistanceInvariant G source state) (nonempty : state.heap.sizeWord≠0) :
    let extracted:=(state.extractReady nonempty).val
    DistanceInvariant G source
      (scanDijkstraVertex incidences extracted.2.1 extracted.1.weight extracted.2.2).val :=by
  let extracted:=(state.extractReady nonempty).val
  let vertex:=extracted.2.1
  let marked:=extracted.2.2
  let position:=(incidences.first vertex).val
  let result:=(scanDijkstraIncidences incidences extracted.1.weight position (incidences.first_le vertex) marked).val
  have exactFrom : (extracted.1.weight : WithTop ℝ)=G.dist source vertex :=
    extracted_distance state invariant.queue source nonempty invariant.source_zero invariant.admissible invariant.frontier
  have markedSafety : LabelSafety G source marked :=by
    refine ⟨state.extractReady_queueInvariant invariant.queue nonempty,?_,?_⟩
    · intro query
      rw [label_extractReady]
      exact invariant.admissible query
    · exact extractReady_exact_settled state source invariant nonempty
  have safe:=scanDijkstraIncidences_safety incidences source vertex extracted.1.weight exactFrom
    position (incidences.first_le vertex) marked markedSafety (correct vertex).1
  have views:=scanDijkstraIncidences_labels incidences extracted.1.weight position (incidences.first_le vertex) marked
  have unchanged:=(scanDijkstraIncidences_analysis incidences extracted.1.weight position
    (incidences.first_le vertex) marked markedSafety.queue).2.1
  have sameSettled (query : Fin G.n) : settled result query=settled marked query :=by
    unfold settled
    simp only [readRetainedScalar_val]
    rw [unchanged]
  have vertexProcessed : settled marked vertex=true :=by
    unfold settled
    rw [state.extractReady_settledRead]
    change (if vertex=vertex then true else _)=true
    simp
  have markedLabel (query : Fin G.n) : label marked query=label state query :=
    label_extractReady state nonempty query
  have scannedLabel (query : Fin G.n) (processed : settled marked query=true) :
      label result query=label state query :=(views.2.1 query processed).trans (markedLabel query)
  have frontier:=scanDijkstraIncidences_source_frontier incidences source vertex extracted.1.weight exactFrom
    position (incidences.first_le vertex) marked markedSafety.exact_settled (correct vertex).1 (correct vertex).2
  change DistanceInvariant G source result
  refine ⟨safe.queue,?_,safe.admissible,safe.exact_settled,?_⟩
  · apply le_antisymm
    · exact (views.1 source).trans ((markedLabel source).trans invariant.source_zero).le
    · simpa only [G.dist_self,WithTop.coe_zero] using safe.admissible source
  · intro query processed edge incident
    have markedProcessed : settled marked query=true :=by rw [←sameSettled];exact processed
    by_cases same : vertex=query
    · subst query
      have exactLabel : label result vertex=(extracted.1.weight : WithTop ℝ) :=
        (safe.exact_settled vertex processed).trans exactFrom.symm
      rw [exactLabel,←WithTop.coe_add]
      exact frontier edge incident
    · have oldProcessed : settled state query=true :=by
        unfold settled at markedProcessed ⊢
        change (readRetainedScalar (state.extractReady nonempty).val.2.2.settled
          (state.extractReady nonempty).val.2.2.settledOwned query).val=true at markedProcessed
        rw [state.extractReady_settledRead,if_neg same] at markedProcessed
        exact markedProcessed
      rw [scannedLabel query markedProcessed]
      exact ((views.1 (G.otherEnd query edge)).trans (markedLabel _).le).trans
        (invariant.frontier query oldProcessed edge incident)

end SSSP.Routing.DijkstraAnalysis
