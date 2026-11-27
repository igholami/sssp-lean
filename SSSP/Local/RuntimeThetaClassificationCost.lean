import SSSP.Local.RuntimeThetaClassification

/-! Bounds for the actual retained-name classification algorithm. Each finite
state performs its packed-name lookup and the bounded support-window search;
no aggregate comparison budget replaces that computation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

theorem classifyRuntimeTheta_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (classifyRuntimeTheta p hmst hlarge v).cost ≤
      30+32*(Nat.clog 2 (26*L G.n+2)+1) := by
  unfold classifyRuntimeTheta
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · simp only [Comp.pure,List.length_nil]; omega
  · rename_i record name key he
    have hn:=namedStateAttachment_bounds G T data.decomp hmst hlarge p.stateNames v record name key he
    have hv : name∈p.supports.map NamedSupportRow.name :=p.positive_name name (by rw [hn.2.2.2];exact hn.1)
    have hw : p.catalogue.supports[(p.catalogue.nameIndex name hv).val].1 ≤ record.1 ∧
        record.1 ≤ p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 :=by
      obtain ⟨hv',hw⟩:=p.theta_support hmst hlarge v record name key he
      exact hw
    have hc := classifyCachedNamedWeight_cost p.catalogue p.grid.grid (26*L G.n)
      (fun id =>(p.grid.frames id).window) name hv record.1 hw
    simp only [List.length_append,List.length_cons,List.length_nil]
    change 1+1+(1+1+(classifyCachedNamedWeight p.catalogue p.grid.grid (26*L G.n)
      (fun id =>(p.grid.frames id).window) name hv record.1 hw).trace.length+1) ≤ _
    change (classifyCachedNamedWeight p.catalogue p.grid.grid (26*L G.n)
      (fun id =>(p.grid.frames id).window) name hv record.1 hw).trace.length ≤ _ at hc
    omega

theorem buildRuntimeThetaClasses_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n) :
    (buildRuntimeThetaClasses p hmst hlarge).cost ≤
      (32+32*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.packing.arrays.inverse.size := by
  unfold buildRuntimeThetaClasses
  rw [buildDependentTable_cost]
  have hs : ((List.finRange computed.prepared.packing.arrays.inverse.size).map
      (fun v =>(classifyRuntimeTheta p hmst hlarge v).cost)).sum ≤
      (30+32*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.packing.arrays.inverse.size := by
    have hg : ∀vs : List (Fin computed.prepared.packing.arrays.inverse.size),
        (vs.map (fun v =>(classifyRuntimeTheta p hmst hlarge v).cost)).sum ≤
          (30+32*(Nat.clog 2 (26*L G.n+2)+1))*vs.length := by
      intro vs
      induction vs with
      | nil => simp
      | cons v rest ih =>
        have hc := classifyRuntimeTheta_cost p hmst hlarge v
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        nlinarith
    simpa only [List.length_finRange] using hg (List.finRange computed.prepared.packing.arrays.inverse.size)
  nlinarith

end SSSP.Local
