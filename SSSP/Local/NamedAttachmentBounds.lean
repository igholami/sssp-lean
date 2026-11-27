import SSSP.Local.RuntimeAttachmentNaming
import SSSP.Local.ThresholdComponents

/-! Polynomial support bounds for the actual selected B₀ macro and actual LCA
scale name. These arguments use the name's numeric value, not cut incidence. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

 theorem localMacro_sigma_pos (e : Fin (reducedGraph G T).m)
    (hm : (localRadialParams G T D).isMacro e=true) :
    0<D.sigma (D.owner ((reducedGraph G T).u e)) (D.owner ((reducedGraph G T).v e)) := by
  have hmacro:=(localIsMacro_iff G T D e).mp hm
  have hw:=(reducedGraph G T).w_pos e
  by_contra hn
  have hs : D.sigma (D.owner ((reducedGraph G T).u e)) (D.owner ((reducedGraph G T).v e))≤0 :=le_of_not_gt hn
  have hmul : (G.n : ℝ)^3*D.sigma (D.owner ((reducedGraph G T).u e))
      (D.owner ((reducedGraph G T).v e))≤0 :=mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
  linarith [hmacro.2]

 theorem namedRuntimeAttachment_bounds (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (index : StoredOwnerBottleneck D 1)
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (base : RuntimeBaseWitnesses (localRadialParams G T D) input)
    (attachments : RuntimeAttachmentWitnesses (localRadialParams G T D) input base)
    (B : Fin input.partition.size)
    (record : ArgminOriginRecord input.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin index.size) (key : ℝ)
    (h : (nameRuntimeAttachment index attachments.names B).val=some (record,name,key)) :
    0<key ∧key≤record.1 ∧
      record.1≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*(G.n : ℝ)^3*key ∧
      index.index.height name=key := by
  obtain ⟨hsource,hquery⟩:=(nameRuntimeAttachment_found index attachments.names B record name key).mp h
  obtain ⟨hblock,hθ,hmin,hb0,hactive,hweight⟩:=attachments.found B record.1 record.2.1 record.2.2.1 record.2.2.2 hsource
  have hq : (queryOwnerBottleneckName index ((reducedGraph G T).u record.2.2.2)
      ((reducedGraph G T).v record.2.2.2)).val=some (name,key) :=hquery
  have hk:=queryOwnerBottleneckName_found index _ _ name key hq
  have hpos:=localMacro_sigma_pos G T D record.2.2.2 hactive
  have hmacro:=(localIsMacro_iff G T D record.2.2.2).mp hactive
  have hsigle:= (D.intercell_bounds (reducedSpanningTree_isMST G T hmst)
    (Or.inl ⟨rfl,rfl⟩) hmacro.1).2.2
  have hsupport:=(local_supportbase G T hmst hlarge D (input.packing.index.symm record.2.1)).2
    record.2.2.1 record.1 hb0 hθ
  have hc : 0≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2 :=by positivity
  refine ⟨by rw [hk.2];exact hpos,?_,?_,hk.1⟩
  · calc key = D.sigma (D.owner ((reducedGraph G T).u record.2.2.2))
          (D.owner ((reducedGraph G T).v record.2.2.2)) :=hk.2
      _ ≤ (reducedGraph G T).w record.2.2.2 :=hsigle
      _ = record.2.2.1 :=hweight
      _ ≤ record.1 :=hsupport.2.1
  · calc record.1 ≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*record.2.2.1 :=hsupport.2.2.1
      _ =3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*(reducedGraph G T).w record.2.2.2 :=by rw [hweight]
      _ ≤3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*
          ((G.n : ℝ)^3*D.sigma (D.owner ((reducedGraph G T).u record.2.2.2))
            (D.owner ((reducedGraph G T).v record.2.2.2))) :=mul_le_mul_of_nonneg_left hmacro.2 hc
      _ =3*(D.h : ℝ)*((localRadialParams G T D).K : ℝ)^2*(G.n : ℝ)^3*key :=by rw [hk.2];ring

 theorem namedRuntimeAttachment_present (index : StoredOwnerBottleneck D 1)
    (input : PreparedRuntimeRadialGraph (localRadialParams G T D))
    (base : RuntimeBaseWitnesses (localRadialParams G T D) input)
    (attachments : RuntimeAttachmentWitnesses (localRadialParams G T D) input base)
    (B : Fin input.partition.size) :
    (nameRuntimeAttachment index attachments.names B).val.isSome=(attachments.names B).isSome := by
  rw [nameRuntimeAttachment_val]
  cases hm : attachments.names B with
  | none =>rfl
  | some record =>
    obtain ⟨hblock,hθ,hmin,hb0,hactive,hweight⟩:=attachments.found B record.1 record.2.1 record.2.2.1 record.2.2.2 hm
    have hp:=queryOwnerBottleneckName_present index ((reducedGraph G T).u record.2.2.2)
      ((reducedGraph G T).v record.2.2.2) (localMacro_sigma_pos G T D _ hactive)
    change ((queryMacroBottleneckName index record.2.2.2).val.map (fun pair =>(record,pair.1,pair.2))).isSome=true
    simpa only [Option.isSome_map,queryMacroBottleneckName,Comp.bind_val',Comp.emit_val] using hp

end SSSP.Local
