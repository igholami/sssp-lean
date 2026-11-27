import SSSP.Local.RuntimeTinyActiveFibers
import SSSP.Local.RuntimeCutoffThetaBound

/-! Aligned fibers lift strictly below an active global threshold, whether
activation came from a significant edge or a finite θ attachment. -/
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

 theorem runtimeAligned_activeFiberSCC (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i) (W : ℝ)
    (hactive : (prelude.cutoffs.2 B).value<W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B)
    (he : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hp : 0≤(prelude.cutoffs.2 B).value := by
    rw [((prelude.cutoffs.2 B).aligned i hclass).1]
    exact (p.grid.grid.base_pos i).le
  have hc := runtimeAlignedFiber_scc out representative hmst (prelude.cutoffs.2 B).value hp B i hclass
    u v hu le_rfl he
  obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := hc
  exact ⟨⟨forward,hf.trans_lt hactive⟩,⟨backward,hb.trans_lt hactive⟩⟩

 theorem runtimeAligned_thetaActiveFiberSCC (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i) (W : ℝ)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : computed.prepared.partition.stateBlock s=B) (th : ℝ)
    (hth : theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=
      (th : WithTop ℝ)) (hactive : th<W)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B)
    (he : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v) :
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  have hns : 2≤(computed.trees B).block.graph.n := by
    have hh := (prelude.cutoffs.2 B).active
    rw [hclass] at hh
    have hb : (decide (2≤(computed.trees B).block.graph.n) && prelude.cutoffs.1.val B)=true := by simpa only [Option.isSome_some] using hh.symm
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
  have hcut := runtimeCutoff_le_theta p prelude hmst hlarge B hns s hs th hth
  exact runtimeAligned_activeFiberSCC out representative hmst B i hclass W (hcut.trans_lt hactive) u v hu he

end SSSP.Local
