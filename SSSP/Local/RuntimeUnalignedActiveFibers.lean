import SSSP.Local.RuntimeBlockAttachmentSemantics
import SSSP.Local.RuntimeBlockThresholdSCC

/-! An actual unaligned block becomes connected strictly before any finite
attachment threshold in that block. This is the active-fiber lifting invariant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

 theorem runtimeUnaligned_activeBlockSCC (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hunaligned : (prelude.cutoffs.2 B).classID=none)
    (W : ℝ) (hW : 0<W)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : computed.prepared.partition.stateBlock s=B) (th : ℝ)
    (hth : theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=
      (th : WithTop ℝ)) (hactive : th<W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B) (hv : computed.prepared.partition.stateBlock v=B) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp hu
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hv
  by_cases hns : 2≤(computed.trees B).block.graph.n
  · obtain ⟨record,name,key,hname⟩ := runtimeBlockName_present_of_theta p B s hs th hth
    have hk := runtimeBlockName_le_theta p hmst hlarge B record name key hname s hs th hth
    have hp := (p.block_name_bounds hmst hlarge B record name key hname hns).1
    have hhalf : key/2<W := by linarith
    have hc := runtimeUnaligned_blockSCC hmst hlarge B hns hunaligned record name key hname i j
    rw [hi,hj] at hc
    obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hc
    exact ⟨⟨forward,hf.trans_lt hhalf⟩,⟨backward,hb.trans_lt hhalf⟩⟩
  · have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
    have huv : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
    rw [huv]
    exact dirThresholdSCC_refl G T data.decomp hW _

end SSSP.Local
