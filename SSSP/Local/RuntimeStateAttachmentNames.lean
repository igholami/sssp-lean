import SSSP.Local.RuntimeAttachmentNaming
import SSSP.Local.NamedAttachmentBounds

/-! Name every finite state attachment, not only each block's θ minimizer.
All records retain their actual physical macro ID and LCA scale-name ID. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} {D : OwnerDecomp G T b}
    {P : RadialParams G} {input : PreparedRuntimeRadialGraph P} {base : RuntimeBaseWitnesses P input}

structure RuntimeStateAttachmentNames (source : RuntimeAttachmentWitnesses P input base)
    (index : StoredOwnerBottleneck D 1) where
  minima : Fin input.packing.arrays.inverse.size →WitnessedMinimum (Fin input.packing.arrays.inverse.size)
  minima_eq : minima=(buildStateArgminTable (fun v =>v) source.threshold).val
  origins : Fin input.packing.arrays.inverse.size →Option (ArgminOriginRecord input.packing.arrays.inverse.size G.m)
  origins_eq : ∀v,origins v=(lookupArgminOrigin minima base.base v).val
  names : Fin input.packing.arrays.inverse.size →Option (NamedAttachmentRecord input.packing.arrays.inverse.size G.m index.size)
  names_eq : ∀v,names v=(nameRuntimeAttachment index origins v).val

noncomputable def buildRuntimeStateAttachmentNames (source : RuntimeAttachmentWitnesses P input base)
    (index : StoredOwnerBottleneck D 1) : Comp (RuntimeStateAttachmentNames source index) :=
  let minima:=buildStateArgminTable (fun v =>v) source.threshold
  let origins:=buildArgminOriginTable minima.val base.base
  let names:=buildNamedAttachmentTable index origins.val.val
  { val := {
      minima:=minima.val
      minima_eq:=rfl
      origins:=origins.val.val
      origins_eq:=origins.val.property
      names:=names.val.val
      names_eq:=names.val.property }
    trace:=minima.trace++origins.trace++names.trace }

theorem buildRuntimeStateAttachmentNames_cost (source : RuntimeAttachmentWitnesses P input base)
    (index : StoredOwnerBottleneck D 1) :
    (buildRuntimeStateAttachmentNames source index).cost ≤
      (20*treeQueryOverhead+58)*input.packing.arrays.inverse.size+1 := by
  let minima:=buildStateArgminTable (fun v =>v) source.threshold
  let origins:=buildArgminOriginTable minima.val base.base
  let names:=buildNamedAttachmentTable index origins.val.val
  have hm:=buildStateArgminTable_cost (fun v =>v) source.threshold
  have ho:=buildArgminOriginTable_cost minima.val base.base
  have hn:=buildNamedAttachmentTable_cost index origins.val.val
  change minima.cost ≤ _ at hm
  change origins.cost ≤ _ at ho
  change names.cost ≤ _ at hn
  unfold buildRuntimeStateAttachmentNames
  simp only [Comp.cost,List.length_append]
  change minima.cost+origins.cost+names.cost ≤ _
  nlinarith

namespace RuntimeStateAttachmentNames
variable {source : RuntimeAttachmentWitnesses P input base} {index : StoredOwnerBottleneck D 1}
    (data : RuntimeStateAttachmentNames source index)

theorem minimum_value (v : Fin input.packing.arrays.inverse.size) :
    WitnessedMinimum.value (data.minima v)=source.threshold v := by
  rw [data.minima_eq]
  apply le_antisymm
  · exact (buildStateArgminTable_spec (fun v =>v) source.threshold v _).mp (le_refl _) v rfl
  · apply (buildStateArgminTable_spec (fun v =>v) source.threshold v _).mpr
    intro w hw
    subst w
    exact le_refl _

theorem found (v : Fin input.packing.arrays.inverse.size)
    (record : ArgminOriginRecord input.packing.arrays.inverse.size G.m) (name : Fin index.size) (key : ℝ)
    (h : data.names v=some (record,name,key)) :
    record.2.1=v ∧theta P (input.packing.index.symm v)=(record.1 : WithTop ℝ) ∧
    B_0 P (input.packing.index.symm v)=(record.2.2.1 : WithTop ℝ) ∧
    P.isMacro record.2.2.2=true ∧G.w record.2.2.2=record.2.2.1 ∧
    index.index.height name=key ∧key=D.sigma (D.owner (G.u record.2.2.2)) (D.owner (G.v record.2.2.2)) := by
  rw [data.names_eq] at h
  obtain ⟨horigin,hquery⟩:=(nameRuntimeAttachment_found index data.origins v record name key).mp h
  rw [data.origins_eq] at horigin
  obtain ⟨hm,hb⟩:=(lookupArgminOrigin_found data.minima base.base v record.1 record.2.1 record.2.2.1 record.2.2.2).mp horigin
  rw [data.minima_eq] at hm
  have hstate:=buildStateArgminTable_origin (fun v =>v) source.threshold v record.1 record.2.1 hm
  have hθ : theta P (input.packing.index.symm v)=(record.1 : WithTop ℝ) :=by
    rw [←source.threshold_eq v,←hstate.1]
    exact hstate.2
  have hb' : base.base v=some (record.2.2.1,record.2.2.2) :=by rwa [hstate.1] at hb
  have hmacro:=base.base_origin v _ _ hb'
  have hbase:=base.base_eq v
  rw [hb'] at hbase
  have hq : (queryOwnerBottleneckName index (G.u record.2.2.2) (G.v record.2.2.2)).val=some (name,key) :=hquery
  have hkey:=queryOwnerBottleneckName_found index _ _ name key hq
  exact ⟨hstate.1,hθ,hbase.symm,hmacro.1,hmacro.2,hkey.1,hkey.2⟩

theorem origins_present (v : Fin input.packing.arrays.inverse.size) :
    (data.origins v).isSome=(data.minima v).isSome := by
  rw [data.origins_eq,lookupArgminOrigin_val]
  cases hm : data.minima v with
  | none =>rfl
  | some entry =>
    rcases entry with ⟨value,state⟩
    change ((base.base state).map (fun origin =>(value,state,origin.1,origin.2))).isSome=true
    cases hb : base.base state with
    | some origin =>rfl
    | none =>
      have hmin:=hm
      rw [data.minima_eq] at hmin
      have hstate:=buildStateArgminTable_origin (fun v =>v) source.threshold v value state hmin
      have hθ : theta P (input.packing.index.symm state)=(value : WithTop ℝ) :=
        (source.threshold_eq state).symm.trans hstate.2
      have hf : B_0 P (input.packing.index.symm state)<⊤ :=
        (B_0_lt_top_iff_theta_lt_top P _).mpr (by rw [hθ];exact WithTop.coe_lt_top _)
      have hv:=base.base_eq state
      rw [hb] at hv
      exact False.elim ((ne_of_lt hf) hv.symm)

end RuntimeStateAttachmentNames
end SSSP.Local
