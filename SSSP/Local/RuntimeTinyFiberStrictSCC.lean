import SSSP.Local.RuntimeTinyPaperThreshold
import SSSP.Local.RuntimeTinyHeightBounds

/-! True tiny representative fibers are directed SCCs at every positive
threshold at or above their stored cutoff, including singleton blocks. -/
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

 theorem RuntimeTinyJoinEvents.sameRepresentative_strict_scc (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hcut : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).value≤W)
    (he : representative.val u=representative.val v) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  let B := computed.prepared.partition.stateBlock u
  have hvB : computed.prepared.partition.stateBlock v=B := by
    have hu := runtimeTinyRepresentative_block p prelude representative u
    have hv := runtimeTinyRepresentative_block p prelude representative v
    rw [he] at hu
    exact hv.symm.trans hu
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
  by_cases hns : 2≤(computed.trees B).block.graph.n
  · have hrep : (prelude.components B).components.representative i=(prelude.components B).components.representative j := by
      apply (computed.trees B).block.injective
      rw [←representative.property,←representative.property,hi,hj]
      exact he
    have path := out.representative_strict B (prelude.cutoffs.2 B).value le_rfl i j hrep
    rw [hi,hj] at path
    have hp := runtimeCutoff_positive (prelude := prelude) B hns
    have hscc := (out.strict_paths_iff_paper hmst hlarge B hns _ hp le_rfl u v rfl).mp path
    obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hscc
    exact ⟨⟨forward,hf.trans_le hcut⟩,⟨backward,hb.trans_le hcut⟩⟩
  · have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
    have huv : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
    rw [huv]
    exact dirThresholdSCC_refl G T data.decomp hW _

end SSSP.Local
