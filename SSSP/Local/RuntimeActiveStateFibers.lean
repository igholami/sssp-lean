import SSSP.Local.RuntimeAlignedActiveFibers
import SSSP.Local.RuntimeUnalignedActiveFibers

/-! Activation and directed path lifting of the actual global state fibers. -/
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

 def runtimeActiveState (W : ℝ) (u : Fin computed.prepared.packing.arrays.inverse.size) : Prop :=
    (∃s,∃th : ℝ,computed.prepared.partition.stateBlock s=computed.prepared.partition.stateBlock u ∧
      theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=(th : WithTop ℝ) ∧th<W) ∨
    ∃i,(prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).classID=some i ∧
      (prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).value<W

 theorem runtimeActiveState_same_block (W : ℝ)
    {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (hb : computed.prepared.partition.stateBlock u=computed.prepared.partition.stateBlock v) :
    runtimeActiveState p prelude W u ↔runtimeActiveState p prelude W v := by
  unfold runtimeActiveState
  rw [hb]

 theorem runtimeActiveState_fiber (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (ha : runtimeActiveState p prelude W u)
    (he : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v) :
    runtimeActiveState p prelude W v ∧
    DirThresholdSCC G T data.decomp (fun w =>w<W)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  let B := computed.prepared.partition.stateBlock u
  have hvB : computed.prepared.partition.stateBlock v=B := by
    have hu := runtimeGlobalTerminalSpec_block p prelude representative u
    have hv := runtimeGlobalTerminalSpec_block p prelude representative v
    rw [he] at hu
    exact hv.symm.trans hu
  refine ⟨(runtimeActiveState_same_block p prelude W hvB.symm).mp ha,?_⟩
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    rcases ha with ⟨s,th,hs,hth,hactive⟩|⟨i,hi,_⟩
    · exact runtimeUnaligned_activeBlockSCC p prelude hmst hlarge B hc W hW s hs th hth hactive u v rfl hvB
    · change (prelude.cutoffs.2 B).classID=some i at hi
      rw [hc] at hi
      cases hi
  | some i =>
    rcases ha with ⟨s,th,hs,hth,hactive⟩|⟨j,hj,hactive⟩
    · exact runtimeAligned_thetaActiveFiberSCC out representative hmst hlarge B i hc W s hs th hth hactive u v rfl he
    · exact runtimeAligned_activeFiberSCC out representative hmst B i hc W hactive u v rfl he

end SSSP.Local
