import SSSP.Routing.RetainedDijkstraIncidenceRead
import SSSP.Primitives.RetainedIncidenceSemantics

/-! Erased relation between the actual decoded incidence packet and the
undirected graph edge. No semantic adjacency enumeration is executed. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem readDijkstraIncident_geometry {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) (origin : Fin G.n)
    (source : incidenceSourceSpec same handle=origin) :
    let packet:=(readDijkstraIncident input same handle).val
    packet.edge∈G.adj origin ∧ packet.vertex=G.otherEnd origin packet.edge ∧
      packet.weight=G.w packet.edge :=by
  rw [readDijkstraIncident_val]
  dsimp only
  unfold incidenceSourceSpec at source
  cases orientation : incidenceForwardSpec handle.val
  · simp only [orientation,Bool.false_eq_true,↓reduceIte] at source ⊢
    refine ⟨(G.adj_mem _ _).mpr (Or.inr source),?_,True.intro⟩
    unfold Multigraph.otherEnd
    by_cases first : G.u (incidenceEdgeSpec same handle)=origin
    · simp only [first,↓reduceIte]
      exact source.symm
    · simp only [first,↓reduceIte]
  · simp only [orientation,↓reduceIte] at source ⊢
    refine ⟨(G.adj_mem _ _).mpr (Or.inl source),?_,True.intro⟩
    simp only [Multigraph.otherEnd,source,↓reduceIte]

 theorem incidence_edge_coverage {G : Multigraph} {count : ℕ} (same : count=2*G.m)
    (origin : Fin G.n) (edge : Fin G.m) (incident : edge∈G.adj origin) :
    ∃handle : Fin count,incidenceSourceSpec same handle=origin ∧ incidenceEdgeSpec same handle=edge :=by
  rcases (G.adj_mem origin edge).mp incident with first|second
  · let handle : Fin count:=⟨2*edge.val,by have h:=edge.isLt;omega⟩
    have division : handle.val/2=edge.val :=by dsimp only [handle];omega
    have decoded : incidenceEdgeSpec same handle=edge :=Fin.ext division
    have forward : incidenceForwardSpec handle.val=true :=by
      unfold incidenceForwardSpec
      rw [division]
      apply decide_eq_true
      dsimp only [handle]
      omega
    exact ⟨handle,by simp only [incidenceSourceSpec,forward,↓reduceIte,decoded,first],decoded⟩
  · let handle : Fin count:=⟨2*edge.val+1,by have h:=edge.isLt;omega⟩
    have division : handle.val/2=edge.val :=by dsimp only [handle];omega
    have decoded : incidenceEdgeSpec same handle=edge :=Fin.ext division
    have backward : incidenceForwardSpec handle.val=false :=by
      unfold incidenceForwardSpec
      rw [division]
      apply decide_eq_false
      dsimp only [handle]
      omega
    exact ⟨handle,by simp only [incidenceSourceSpec,backward,Bool.false_eq_true,↓reduceIte,decoded,second],decoded⟩

end SSSP.Routing
