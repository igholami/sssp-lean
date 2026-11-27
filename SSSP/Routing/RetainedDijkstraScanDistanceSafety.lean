import SSSP.Routing.RetainedDijkstraDistanceSafety
import SSSP.Routing.RetainedDijkstraScanInvariant
import SSSP.Routing.RetainedDijkstraScanLabels
import SSSP.Routing.RetainedDijkstraIncidenceGeometry

/-! Shortest-label safety through the actual incidence-pointer loop.
The source/coverage conditions below are erased graph-correctness properties,
proved for the incidence constructor; they are not execution-cost premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

structure LabelSafety {capacity : ℕ} (G : Multigraph) (source : Fin G.n)
    {live : List (ScalarSpan capacity)} (state : RetainedDijkstraState capacity G.n live) : Prop where
  queue : state.QueueInvariant
  admissible : ∀query,G.dist source query≤label state query
  exact_settled : ∀query,settled state query=true→label state query=G.dist source query

 theorem scanDijkstraIncidences_safety {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (source origin : Fin G.n) (distance : ℝ)
    (exactFrom : (distance : WithTop ℝ)=G.dist source origin)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedDijkstraState capacity G.n currentLive) (initial : LabelSafety G source state)
    (sources : ∀handle∈incidences.buckets.chainFrom position,
      incidenceSourceSpec incidences.handleCount_eq handle=origin) :
    LabelSafety G source (scanDijkstraIncidences incidences distance position bounded state).val :=by
  apply scanDijkstraIncidences_preserves incidences distance position bounded (LabelSafety G source) state initial
  intro current holds handle member
  have geometry:=readDijkstraIncident_geometry incidences.borrowInput incidences.handleCount_eq handle origin (sources handle member)
  let packet:=(readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val
  change packet.edge∈G.adj origin ∧ packet.vertex=G.otherEnd origin packet.edge ∧ packet.weight=G.w packet.edge at geometry
  refine ⟨current.relaxEdge_queueInvariant holds.queue _ _ _ _,?_,?_⟩
  · rw [geometry.2.1,geometry.2.2]
    exact relaxEdge_admissible current source origin packet.edge geometry.1 distance exactFrom holds.admissible
  · exact relaxEdge_exact_settled current source _ _ _ _ holds.exact_settled

 theorem scanDijkstraIncidences_source_frontier {capacity : ℕ} {G : Multigraph}
    {sourceLive currentLive : List (ScalarSpan capacity)} {input : ReadonlyGraphInput capacity G sourceLive}
    (incidences : RetainedIncidences input) (source origin : Fin G.n) (distance : ℝ)
    (exactFrom : (distance : WithTop ℝ)=G.dist source origin)
    (position : ℕ) (bounded : position≤ incidences.handleCountWord)
    (state : RetainedDijkstraState capacity G.n currentLive)
    (oldExact : ∀query,settled state query=true→label state query=G.dist source query)
    (sources : ∀handle∈incidences.buckets.chainFrom position,
      incidenceSourceSpec incidences.handleCount_eq handle=origin)
    (covers : ∀edge∈G.adj origin,∃handle∈incidences.buckets.chainFrom position,
      incidenceEdgeSpec incidences.handleCount_eq handle=edge) :
    ∀edge∈G.adj origin,
      label (scanDijkstraIncidences incidences distance position bounded state).val (G.otherEnd origin edge)≤
        ((distance+G.w edge : ℝ) : WithTop ℝ) :=by
  intro edge incident
  have observations:=scanDijkstraIncidences_labels incidences distance position bounded state
  cases processed : settled state (G.otherEnd origin edge)
  · obtain ⟨handle,member,decoded⟩:=covers edge incident
    have geometry:=readDijkstraIncident_geometry incidences.borrowInput incidences.handleCount_eq handle origin (sources handle member)
    have packetEdge : (readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val.edge=edge :=by
      rw [readDijkstraIncident_val]
      exact decoded
    have packetVertex : (readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val.vertex=G.otherEnd origin edge :=by
      rw [geometry.2.1,packetEdge]
    have packetWeight : (readDijkstraIncident incidences.borrowInput incidences.handleCount_eq handle).val.weight=G.w edge :=by
      rw [geometry.2.2,packetEdge]
    have update:=observations.2.2 handle member
    simpa only [packetVertex,packetWeight] using update (by simpa only [packetVertex] using processed)
  · have step:=G.edgeStep_otherEnd ((G.adj_mem origin edge).mp incident)
    have bound:=G.dist_le_add_edge (s:=source) step
    rw [←exactFrom,←WithTop.coe_add] at bound
    exact (observations.1 _).trans ((oldExact _ processed).le.trans bound)

end SSSP.Routing.DijkstraAnalysis
