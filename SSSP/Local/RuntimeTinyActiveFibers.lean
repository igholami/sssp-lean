import SSSP.Local.RuntimeTinyJoinSoundness
import SSSP.Local.RuntimeGlobalTerminalMap

/-! Lifting actual aligned terminal fibers once their cutoff is active. -/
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

 theorem RuntimeTinyJoinEvents.sameRepresentative_scc (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (W : ℝ) (hW : 0≤W) (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hcut : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).value≤W)
    (he : representative.val u=representative.val v) :
    DirThresholdSCC G T data.decomp (fun w =>w≤W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  let B := computed.prepared.partition.stateBlock u
  have hvB : computed.prepared.partition.stateBlock v=B := by
    have hu := runtimeTinyRepresentative_block p prelude representative u
    have hv := runtimeTinyRepresentative_block p prelude representative v
    rw [he] at hu
    exact hv.symm.trans hu
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hvB
  have hrep : (prelude.components B).components.representative i=
      (prelude.components B).components.representative j := by
    apply (computed.trees B).block.injective
    rw [←representative.property,←representative.property,hi,hj]
    exact he
  have hc := out.representative_strict B W hcut i j hrep
  rw [hi,hj] at hc
  exact out.paths_scc hmst W hW hc

 theorem runtimeAlignedFiber_scc (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (W : ℝ) (hW : 0≤W) (B : Fin computed.prepared.partition.size)
    (i : Fin p.grid.grid.len) (hclass : (prelude.cutoffs.2 B).classID=some i)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B)
    (hcut : (prelude.cutoffs.2 B).value≤W)
    (he : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v) :
    DirThresholdSCC G T data.decomp (fun w =>w≤W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hv : computed.prepared.partition.stateBlock v=B := by
    have hu' := runtimeGlobalTerminalSpec_block p prelude representative u
    have hv' := runtimeGlobalTerminalSpec_block p prelude representative v
    rw [he] at hu'
    exact hv'.symm.trans (hu'.trans hu)
  have hrep : representative.val u=representative.val v := by
    rw [runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass u hu,
      runtimeGlobalTerminalSpec_aligned p prelude representative B i hclass v hv] at he
    exact he
  exact out.sameRepresentative_scc representative hmst W hW u v (by rwa [hu]) hrep

end SSSP.Local
