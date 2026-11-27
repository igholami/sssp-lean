import SSSP.Local.RuntimeActiveJoinFibers
import SSSP.Local.RuntimeBlockAttachmentSemantics

/-! An unaligned state fiber is inactive below its retained attachment key. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

 theorem runtimeUnaligned_notActive (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (hclass : (prelude.cutoffs.2 B).classID=none)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (u : Fin computed.prepared.packing.arrays.inverse.size) (hu : computed.prepared.partition.stateBlock u=B) :
    ¬runtimeActiveState p prelude key u := by
  intro ha
  unfold runtimeActiveState at ha
  rw [hu] at ha
  rcases ha with ⟨s,th,hs,hth,hactive⟩|⟨j,hj,_⟩
  · have hh := runtimeBlockName_le_theta p hmst hlarge B record name key hname s hs th hth
    exact not_lt_of_ge hh hactive
  · rw [hclass] at hj
    cases hj

end SSSP.Local
