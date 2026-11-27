import SSSP.Auxiliary.OwnerEndpointCache
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalAtomRuntime (D := D) (cert := cert))
  (arrays : OwnerMarkerArrays (D := D) (cert := cert))
  (equiv : Fin arrays.size ≃ Fin (markerDAG D cert).k)
  (hlabels : ∀id,paperOwnerMarkerLabel (D := D) (cert := cert) (equiv id)=arrays.labels id)
  (rows : Array (RetainedOwnerWidthCalendar arrays))
  (rowComplete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
    ∃i : Fin rows.size,rows[i.val].piece=piece ∧ rows[i.val].q=q)

noncomputable def buildOwnerEndpointCache : Comp (OwnerEndpointCache arrays equiv) :=
  let run:=buildOwnerWidthKeys data
  Comp.bind (⟨⟨run.val,rfl⟩,run.trace⟩ :
    Comp {keys : List (OwnerWidthKey (D := D) (cert := cert)) // keys=run.val}) fun keys=>
      have hc : ∀v : OwnerEndpointVertex (D := D) (cert := cert),
          ∃i : Fin keys.val.length,keys.val[i.val].vertex=v.val := by
        intro v
        have hv : v.val∈keys.val.map OwnerWidthKey.vertex := by
          rw [keys.property,buildOwnerWidthKeys_vertices]
          exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true v.property⟩
        obtain ⟨key,hkey,hvertex⟩:=List.mem_map.mp hv
        obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hkey
        exact ⟨⟨i,hi⟩,(congrArg OwnerWidthKey.vertex he).trans hvertex⟩
      buildOwnerEndpointCacheFromKeys arrays equiv hlabels keys.val rows hc rowComplete

theorem buildOwnerEndpointCache_cost :
    (buildOwnerEndpointCache data arrays equiv hlabels rows rowComplete).cost≤
      220*(auxGraph D cert).n+40*rows.size+
      8*Nat.clog 2 (21*(auxGraph D cert).n+1)+12 := by
  have hk:=buildOwnerWidthKeys_cost data
  have hl : (buildOwnerWidthKeys data).val.length≤(auxGraph D cert).n := by
    have he:=congrArg List.length (buildOwnerWidthKeys_vertices data)
    simp only [List.length_map] at he
    exact he.le.trans ((List.length_filter_le _ _).trans_eq (List.length_finRange (n := (auxGraph D cert).n)))
  have hc : ∀v : OwnerEndpointVertex (D := D) (cert := cert),
      ∃i : Fin (buildOwnerWidthKeys data).val.length,(buildOwnerWidthKeys data).val[i.val].vertex=v.val := by
    intro v
    have hv : v.val∈(buildOwnerWidthKeys data).val.map OwnerWidthKey.vertex := by
      rw [buildOwnerWidthKeys_vertices]
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true v.property⟩
    obtain ⟨key,hkey,hvertex⟩:=List.mem_map.mp hv
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hkey
    exact ⟨⟨i,hi⟩,(congrArg OwnerWidthKey.vertex he).trans hvertex⟩
  have he:=buildOwnerEndpointCacheFromKeys_cost arrays equiv hlabels
    (buildOwnerWidthKeys data).val rows hc rowComplete
  unfold buildOwnerEndpointCache
  simp only [Comp.bind_cost']
  change (buildOwnerWidthKeys data).cost+
    (buildOwnerEndpointCacheFromKeys arrays equiv hlabels (buildOwnerWidthKeys data).val rows hc rowComplete).cost≤_
  omega
end SSSP.Auxiliary
