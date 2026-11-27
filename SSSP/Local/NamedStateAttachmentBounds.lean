import SSSP.Local.RuntimeStateAttachmentNames
import SSSP.Local.LocalGeneralGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

 theorem RuntimeStateAttachmentNames.origin_found {H : PosGraph} {S : SpanningTree H.toMultigraph}
    {b : ℕ} {D : OwnerDecomp H S b} {P : RadialParams H} {input : PreparedRuntimeRadialGraph P}
    {base : RuntimeBaseWitnesses P input} {source : RuntimeAttachmentWitnesses P input base}
    {index : StoredOwnerBottleneck D 1} (data : RuntimeStateAttachmentNames source index)
    (v : Fin input.packing.arrays.inverse.size) (record : ArgminOriginRecord input.packing.arrays.inverse.size H.m)
    (h : data.origins v=some record) :
    record.2.1=v ∧theta P (input.packing.index.symm v)=(record.1 : WithTop ℝ) ∧
    B_0 P (input.packing.index.symm v)=(record.2.2.1 : WithTop ℝ) ∧
    P.isMacro record.2.2.2=true ∧H.w record.2.2.2=record.2.2.1 := by
  rw [data.origins_eq] at h
  obtain ⟨hm,hb⟩:=(lookupArgminOrigin_found data.minima base.base v record.1 record.2.1 record.2.2.1 record.2.2.2).mp h
  rw [data.minima_eq] at hm
  have hs:=buildStateArgminTable_origin (fun v =>v) source.threshold v record.1 record.2.1 hm
  have hθ : theta P (input.packing.index.symm v)=(record.1 : WithTop ℝ) :=by
    rw [←source.threshold_eq v,←hs.1]
    exact hs.2
  have hb' : base.base v=some (record.2.2.1,record.2.2.2) :=by rwa [hs.1] at hb
  have hmacro:=base.base_origin v _ _ hb'
  have hv:=base.base_eq v
  rw [hb'] at hv
  exact ⟨hs.1,hθ,hv.symm,hmacro.1,hmacro.2⟩

private theorem witnessed_isSome {α : Type} (key : WitnessedMinimum α) :
    key.isSome=decide (WitnessedMinimum.value key≠⊤) := by
  cases key <;> simp [WitnessedMinimum.value]

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {input : PreparedRuntimeRadialGraph (localRadialParams G T D)}
    {base : RuntimeBaseWitnesses (localRadialParams G T D) input}
    {source : RuntimeAttachmentWitnesses (localRadialParams G T D) input base}
    {index : StoredOwnerBottleneck D 1}

 theorem namedStateAttachment_present (data : RuntimeStateAttachmentNames source index)
    (v : Fin input.packing.arrays.inverse.size) :
    (data.names v).isSome=decide (theta (localRadialParams G T D) (input.packing.index.symm v)≠⊤) := by
  have hp : (data.names v).isSome=(data.origins v).isSome :=by
    rw [data.names_eq,nameRuntimeAttachment_val]
    cases ho : data.origins v with
    | none =>rfl
    | some record =>
      obtain ⟨hs,hθ,hbase,hmacro,hweight⟩:=data.origin_found v record ho
      have hq:=queryOwnerBottleneckName_present index ((reducedGraph G T).u record.2.2.2)
        ((reducedGraph G T).v record.2.2.2) (localMacro_sigma_pos G T D _ hmacro)
      change ((queryMacroBottleneckName index record.2.2.2).val.map (fun pair =>(record,pair.1,pair.2))).isSome=true
      simpa only [Option.isSome_map,queryMacroBottleneckName,Comp.bind_val',Comp.emit_val] using hq
  rw [hp,data.origins_present,witnessed_isSome,data.minimum_value,source.threshold_eq]

 theorem namedStateAttachment_bounds (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (data : RuntimeStateAttachmentNames source index) (v : Fin input.packing.arrays.inverse.size)
    (record : ArgminOriginRecord input.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin index.size) (key : ℝ) (h : data.names v=some (record,name,key)) :
    0<key ∧key≤record.1 ∧record.1≤(G.n : ℝ)^8*key ∧index.index.height name=key := by
  obtain ⟨hs,hθ,hbase,hmacro,hweight,hheight,hkey⟩:=data.found v record name key h
  have hmac:=(localIsMacro_iff G T D record.2.2.2).mp hmacro
  have hsigle:=(D.intercell_bounds (reducedSpanningTree_isMST G T hmst)
    (Or.inl ⟨rfl,rfl⟩) hmac.1).2.2
  have hpos:=localMacro_sigma_pos G T D _ hmacro
  have hb:=(local_supportbase G T hmst hlarge D (input.packing.index.symm v)).2
    record.2.2.1 record.1 hbase hθ
  have hpoly:=(local_poly_factor_le G T hlarge D).1
  have hcoeff : 0≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2 :=by positivity
  refine ⟨by rw [hkey];exact hpos,?_,?_,hheight⟩
  · calc key =D.sigma (D.owner ((reducedGraph G T).u record.2.2.2))
          (D.owner ((reducedGraph G T).v record.2.2.2)) :=hkey
      _ ≤ (reducedGraph G T).w record.2.2.2 :=hsigle
      _ =record.2.2.1 :=hweight
      _ ≤record.1 :=hb.2.1
  · calc record.1 ≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*record.2.2.1 :=hb.2.2.1
      _ =3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*(reducedGraph G T).w record.2.2.2 :=by rw [hweight]
      _ ≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*
          ((G.n : ℝ)^3*D.sigma (D.owner ((reducedGraph G T).u record.2.2.2))
            (D.owner ((reducedGraph G T).v record.2.2.2))) :=mul_le_mul_of_nonneg_left hmac.2 hcoeff
      _ =3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*((G.n : ℝ)^3*key) :=by rw [hkey]
      _ ≤(G.n : ℝ)^5*((G.n : ℝ)^3*key) :=mul_le_mul_of_nonneg_right hpoly (by rw [hkey];positivity)
      _ =(G.n : ℝ)^8*key :=by ring

end SSSP.Local
