import SSSP.Primitives.RetainedIncidenceAccess

/-! Three fixed register results for an incident edge, not a compound stored
array cell. One actual decoder supplies the edge-ID and charged orientation
branch, then actual endpoint/weight columns supply the other two registers. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure DijkstraIncident (G : Multigraph) where
  edge : Fin G.m
  vertex : Fin G.n
  weight : ℝ

@[inline] def readDijkstraIncident {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : Comp (DijkstraIncident G) :=
  (decodeRetainedIncidence same handle).bind fun decoded =>
  (if decoded.2 then input.readTarget decoded.1 else input.readSource decoded.1).bind fun vertex =>
  (input.readWeight decoded.1).bind fun weight =>Comp.pure ⟨decoded.1,vertex,weight⟩

 theorem readDijkstraIncident_cost {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) : (readDijkstraIncident input same handle).cost=12 :=by
  simp only [readDijkstraIncident,Comp.bind_cost',decodeRetainedIncidence_cost,Comp.pure_cost]
  split_ifs <;>simp only [ReadonlyGraphInput.readTarget_cost,ReadonlyGraphInput.readSource_cost,
    ReadonlyGraphInput.readWeight_cost]

 theorem readDijkstraIncident_val {capacity count : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (same : count=2*G.m) (handle : Fin count) :
    (readDijkstraIncident input same handle).val=
      ⟨incidenceEdgeSpec same handle,
        if incidenceForwardSpec handle.val then G.v (incidenceEdgeSpec same handle) else G.u (incidenceEdgeSpec same handle),
        G.w (incidenceEdgeSpec same handle)⟩ :=by
  simp only [readDijkstraIncident,Comp.bind_val',decodeRetainedIncidence_val,Comp.pure_val]
  split_ifs <;>simp only [ReadonlyGraphInput.readTarget_val,ReadonlyGraphInput.readSource_val,
    ReadonlyGraphInput.readWeight_val]

end SSSP.Routing
