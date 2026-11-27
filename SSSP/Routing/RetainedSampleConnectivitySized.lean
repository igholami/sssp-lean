import SSSP.Routing.RetainedSampleConnectivity

/-! Cached vertex count entry for the concrete connectivity builder. This is
the executable interface: `vertices` is the retained input register, while its
agreement with the paper graph is erased. The unsized convenience wrapper is
only a dimensional reference for mathematical statements. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def readSampleEndpointsWithSize {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (vertices : ℕ) (vertices_eq : vertices=G.t) (i : Fin data.count) : Comp (Fin vertices×Fin vertices) :=
  let read:=data.readEndpoints i
  ⟨(Fin.cast vertices_eq.symm read.val.1,Fin.cast vertices_eq.symm read.val.2),read.trace⟩

 theorem readSampleEndpointsWithSize_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (vertices : ℕ) (vertices_eq : vertices=G.t) (i : Fin data.count) :
    (readSampleEndpointsWithSize data vertices vertices_eq i).cost=12 :=data.readEndpoints_cost i

noncomputable def buildRetainedSampleConnectivityWithSize {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (vertices : ℕ) (vertices_eq : vertices=G.t)
    (space : data.order.after.cursor+15+5*vertices≤capacity) :
    Comp (RetainedRoutingPartition (readSampleEndpointsWithSize data vertices vertices_eq) data.order.after
      (data.order.secondSpan::data.order.firstSpan::live)) :=
  buildRetainedRoutingPartition (readSampleEndpointsWithSize data vertices vertices_eq) data.order.after _
    data.order.bounded data.order.columns.currentOwned.2 space

 theorem buildRetainedSampleConnectivityWithSize_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (vertices : ℕ) (vertices_eq : vertices=G.t)
    (space : data.order.after.cursor+15+5*vertices≤capacity) :
    (buildRetainedSampleConnectivityWithSize data vertices vertices_eq space).cost≤
      50*vertices+85+75*data.count+16*(vertices*Nat.clog 2 (vertices+1)) :=
  buildRetainedRoutingPartition_cost _ data.order.after _ data.order.bounded
    data.order.columns.currentOwned.2 space 12 (fun i=>le_of_eq (readSampleEndpointsWithSize_cost _ _ _ i))

end SSSP.Routing
