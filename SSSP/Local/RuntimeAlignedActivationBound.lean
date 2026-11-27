import SSSP.Local.RuntimeActiveJoinFibers

/-! An aligned state fiber is inactive at its own stored cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

 theorem runtimeAligned_notActive (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (u : Fin computed.prepared.packing.arrays.inverse.size)
    (hu : computed.prepared.partition.stateBlock u=B) :
    ¬runtimeActiveState p prelude (prelude.cutoffs.2 B).value u := by
  have hns : 2≤(computed.trees B).block.graph.n := by
    have hh := (prelude.cutoffs.2 B).active
    rw [hclass] at hh
    have hb : (decide (2≤(computed.trees B).block.graph.n) && prelude.cutoffs.1.val B)=true := by
      simpa only [Option.isSome_some] using hh.symm
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
  intro ha
  unfold runtimeActiveState at ha
  rw [hu] at ha
  rcases ha with ⟨s,th,hs,hth,hactive⟩|⟨j,hj,hactive⟩
  · have hh := runtimeCutoff_le_theta p prelude hmst hlarge B hns s hs th hth
    exact not_lt_of_ge hh hactive
  · exact lt_irrefl _ hactive

end SSSP.Local
