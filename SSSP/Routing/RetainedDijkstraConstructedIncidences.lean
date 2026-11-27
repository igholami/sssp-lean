import SSSP.Routing.RetainedDijkstraIncidenceGeometry

/-! Source and coverage certificates for the constructed pointer heads.
Finite lists occur only in these erased proofs, never in vertex scans. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRetainedIncidences_dijkstra_geometry {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) (origin : Fin G.n) :
    let output:=(buildRetainedIncidences input space).val
    (∀handle∈output.buckets.chainFrom (output.first origin).val,
      incidenceSourceSpec output.handleCount_eq handle=origin) ∧
    (∀edge∈G.adj origin,∃handle∈output.buckets.chainFrom (output.first origin).val,
      incidenceEdgeSpec output.handleCount_eq handle=edge) :=by
  dsimp only
  let output:=(buildRetainedIncidences input space).val
  have chain:=buildRetainedIncidences_chain input space origin
  change output.buckets.chain (Fin.cast output.nodeCount_eq.symm origin)=_ at chain
  have head : output.buckets.chainFrom (output.first origin).val=
      (List.finRange output.handleCountWord).filter
        (fun handle=>decide (incidenceSourceSpec output.handleCount_eq handle=origin)) :=
    (output.first_chain origin).trans chain
  refine ⟨?_,?_⟩
  · intro handle member
    rw [head] at member
    exact of_decide_eq_true (List.mem_filter.mp member).2
  · intro edge incident
    obtain ⟨handle,source,decoded⟩:=incidence_edge_coverage output.handleCount_eq origin edge incident
    refine ⟨handle,?_,decoded⟩
    rw [head]
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true source⟩

end SSSP.Routing
