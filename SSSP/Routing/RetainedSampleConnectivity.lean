import SSSP.Routing.RetainedSampleEndpoints
import SSSP.Routing.RetainedRoutingPartitionQueries

/-! The owned sorted sample feeds the physical routing partition directly.
All endpoint loads use returned sorted handles and original scalar columns. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def buildRetainedSampleConnectivity {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (space : data.order.after.cursor+15+5*G.t≤capacity) :
    Comp (RetainedRoutingPartition data.readEndpoints data.order.after
      (data.order.secondSpan::data.order.firstSpan::live)) :=
  buildRetainedRoutingPartition data.readEndpoints data.order.after _ data.order.bounded
    data.order.columns.currentOwned.2 space

 theorem buildRetainedSampleConnectivity_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} {rows : RetainedSampleRecordColumns capacity G n live}
    {before : ScalarArena capacity} (data : RetainedSampleSort rows before)
    (space : data.order.after.cursor+15+5*G.t≤capacity) :
    (buildRetainedSampleConnectivity data space).cost≤
      50*G.t+85+75*data.count+16*(G.t*Nat.clog 2 (G.t+1)) :=
  buildRetainedRoutingPartition_cost data.readEndpoints data.order.after _ data.order.bounded
    data.order.columns.currentOwned.2 space 12 (fun i=>le_of_eq (data.readEndpoints_cost i))

end SSSP.Routing
