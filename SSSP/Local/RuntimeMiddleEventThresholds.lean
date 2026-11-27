import SSSP.Local.RuntimeMiddleThresholdSemantics
import SSSP.Local.RuntimeMiddleQueryFrameFacts

/-! The actual event's retained class supplies every threshold and isolation
premise of the middle forest query theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
 {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
 {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
 {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
 {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

theorem event_thresholds (tiny : RuntimeTinyJoinEvents p prelude) (hmst : T.IsMST)
 (presence : RuntimeMiddleGridPresence prelude) (lower : RuntimeSeparateLowerBound prelude)
 (event : RuntimeMiddleJoinEvent p prelude)
 (u v : Fin computed.prepared.packing.arrays.inverse.size)
 (hu : computed.prepared.partition.stateBlock u=event.original.1) :
 (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(event.lower : WithTop ℝ) ↔
   DirThresholdSCC G T data.decomp (fun w =>w<event.lower)
    (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v)) ∧
 (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(event.lower : WithTop ℝ) ↔
   DirThresholdSCC G T data.decomp (fun w =>w<2*event.lower)
    (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v)) := by
 obtain ⟨grid,hgrid⟩ := Option.isSome_iff_exists.mp event.grid_present
 obtain ⟨hi,he⟩ := event.grid_class grid hgrid
 let i : Fin grid.grid.len := ⟨event.classID.val,hi⟩
 have hc : (prelude.cutoffs.2 event.original.1).value≤grid.grid.base i := by
   exact (event.cutoff_le_lower lower).trans_eq he
 have hiso : ∀s,computed.prepared.partition.stateBlock s=event.original.1 →∀th : ℝ,
   theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=(th : WithTop ℝ) →
   2*grid.grid.base i≤th := by
   intro s hs th ht
   have hh := event.doubled_theta_isolated hmst hlarge (computed.prepared.packing.index.symm s)
     (by simpa only [Equiv.apply_symm_apply] using hs) th ht
   change event.lower=grid.grid.base i at he
   linarith only [hh,he]
 have hs := out.strict_query_iff_paper tiny hmst presence event.original.1 event.unaligned grid hgrid i hc
   (fun s hs th ht =>(by have hh:=hiso s hs th ht;have hp:=grid.grid.base_pos i;linarith only [hh,hp])) u v hu
 have hw := out.weak_query_iff_paper_cut tiny hmst presence event.original.1 event.unaligned grid hgrid i
   (2*grid.grid.base i) (by have hp:=grid.grid.base_pos i;linarith only [hp]) le_rfl (by have hp:=grid.grid.base_pos i;linarith only [hc,hp])
   hiso (fun _ _ _ h =>h) u v hu
 change event.lower=grid.grid.base i at he
 rw [←he] at hs hw
 exact ⟨hs,hw⟩
end RuntimeMiddleJoinForest
end SSSP.Local
