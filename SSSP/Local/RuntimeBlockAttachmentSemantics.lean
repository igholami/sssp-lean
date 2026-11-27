import SSSP.Local.RuntimeNamedBlockBounds

/-! Retained block attachment names exist whenever any state has finite θ,
and their numeric key is below every finite θ in that block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed)

 theorem runtimeBlockName_present_of_theta (B : Fin computed.prepared.partition.size)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : computed.prepared.partition.stateBlock s=B) (th : ℝ)
    (hth : theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=
      (th : WithTop ℝ)) :
    ∃record name key,p.blockNames B=some (record,name,key) := by
  have hpres : (p.blockNames B).isSome=(p.attachments.minima B).isSome := by
    rw [p.blockNames_eq,namedRuntimeAttachment_present,p.attachments.present_iff_minimum]
  have hminle : WitnessedMinimum.value (p.attachments.minima B)≤p.attachments.threshold s := by
    rw [p.attachments.minima_eq]
    exact (buildStateArgminTable_spec computed.prepared.partition.stateBlock p.attachments.threshold B
      (WitnessedMinimum.value ((buildStateArgminTable computed.prepared.partition.stateBlock
        p.attachments.threshold).val B))).mp le_rfl s hs
  have htheta : p.attachments.threshold s=(th : WithTop ℝ) := (p.attachments.threshold_eq s).trans hth
  cases hn : p.blockNames B with
  | none =>
    rw [hn] at hpres
    have hnone : p.attachments.minima B=none := by
      cases hm : p.attachments.minima B with
      | none => rfl
      | some value => simp only [hm,Option.isSome_none,Option.isSome_some,Bool.false_eq_true] at hpres
    rw [hnone,htheta] at hminle
    exact False.elim (by simpa [WitnessedMinimum.value] using hminle)
  | some record =>
    rcases record with ⟨origin,name,key⟩
    exact ⟨origin,name,key,rfl⟩

 theorem runtimeBlockName_le_theta (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (hs : computed.prepared.partition.stateBlock s=B) (th : ℝ)
    (hth : theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm s)=
      (th : WithTop ℝ)) : key≤th := by
  have hn : (nameRuntimeAttachment p.index p.attachments.names B).val=some (record,name,key) := by
    rw [←p.blockNames_eq];exact hname
  have hb := namedRuntimeAttachment_bounds G T data.decomp hmst hlarge p.index computed.prepared
    p.base p.attachments B record name key hn
  have hf := (nameRuntimeAttachment_found p.index p.attachments.names B record name key).mp hn
  have ha := p.attachments.found B record.1 record.2.1 record.2.2.1 record.2.2.2 hf.1
  have hm := ha.2.2.1 s hs
  rw [ha.2.1,hth] at hm
  exact hb.2.1.trans (WithTop.coe_le_coe.mp hm)

end SSSP.Local
