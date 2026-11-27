import SSSP.Local.RuntimeMiddleQueryClass
import SSSP.Local.RuntimeMiddleHeightUpperBound
import SSSP.Local.RuntimeSeparateLowerBound
import SSSP.Local.RuntimeBlockAttachmentSemantics

/-! Every returned middle class is above its block cutoff and strictly below
half every finite block name. Its doubled boundary is isolated from theta. -/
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
namespace RuntimeMiddleJoinEvent
variable (event : RuntimeMiddleJoinEvent p prelude)

theorem frame_nontrivial : 2≤(computed.trees event.original.1).block.graph.n :=
  runtimeSelectedBlock_nontrivial event.original.1 event.original.2.edge event.original.2.selected

theorem cutoff_le_lower (lower : RuntimeSeparateLowerBound prelude) :
    (prelude.cutoffs.2 event.original.1).value≤event.lower := by
  obtain ⟨grid,hgrid⟩ := Option.isSome_iff_exists.mp event.grid_present
  obtain ⟨hi,he⟩ := event.grid_class grid hgrid
  rw [(prelude.cutoffs.2 event.original.1).unaligned event.unaligned,he]
  exact lower event.original.1 grid hgrid _

theorem lower_lt_halfName (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ)
    (hname : p.blockNames event.original.1=some (record,name,key)) : event.lower<key/2 := by
  have hw := runtimeUnaligned_edge_lt_halfName p prelude hmst hlarge event.original.1
    event.frame_nontrivial event.unaligned record name key hname event.original.2.edge
  exact event.lower_le.trans_lt (event.original.2.weight_eq.trans_lt hw)

theorem doubled_theta_isolated (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (t : StateVertex (localRadialParams G T data.decomp))
    (ht : computed.prepared.partition.stateBlock (computed.prepared.packing.index t)=event.original.1)
    (th : ℝ) (hth : theta (localRadialParams G T data.decomp) t=(th : WithTop ℝ)) :
    2*event.lower<th := by
  have hth' : theta (localRadialParams G T data.decomp)
      (computed.prepared.packing.index.symm (computed.prepared.packing.index t))=(th : WithTop ℝ) := by
    simpa only [Equiv.symm_apply_apply] using hth
  obtain ⟨record,name,key,hname⟩ := runtimeBlockName_present_of_theta p event.original.1
    (computed.prepared.packing.index t) ht th hth'
  have hh := event.lower_lt_halfName hmst hlarge record name key hname
  have hk := runtimeBlockName_le_theta p hmst hlarge event.original.1 record name key hname
    (computed.prepared.packing.index t) ht th hth'
  linarith
end RuntimeMiddleJoinEvent
end SSSP.Local
