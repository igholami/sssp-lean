import SSSP.Routing.StoredSamplePreprocessing

/-! Complete actual record preprocessing cost, including the materialized merge
forest and the five-window charged monotone quotient sweep. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildStoredSamplePreprocessing_cost (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (records : List (SampledEdgeRecord G))
    (input_perm : (records.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (input_weights : ∀r∈records,r.weight=S.w s(r.source,r.target)) :
    (buildStoredSamplePreprocessing G ht S records input_perm input_weights).cost≤
      (3000*treeQueryOverhead)*((G.t+S.E.card)*(uParam G.t)^3) := by
  let sortComp :=sortStoredSampleRecords G records
  let sorted :=sortComp.val
  have sorted_weights : ∀r∈sorted,r.weight=S.w s(r.source,r.target) :=
    fun r member =>input_weights r ((sortStoredSampleRecords_perm G records).subset member)
  have hperm_s : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList :=
    ((sortStoredSampleRecords_perm G records).map (fun r =>(r.source,r.target))).trans input_perm
  have hsort_s : (sorted.map fun r =>(r.source,r.target)).Pairwise
      (fun a b =>S.w s(a.1,a.2)≤S.w s(b.1,b.2)) := by
    rw [List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h :=List.pairwise_iff_getElem.mp (sortStoredSampleRecords_sorted G records) i j hi hj hij
    change S.w s((sorted[i]).source,(sorted[i]).target)≤S.w s((sorted[j]).source,(sorted[j]).target)
    rw [←sorted_weights _ (List.getElem_mem hi),←sorted_weights _ (List.getElem_mem hj)]
    exact h
  let bandComp :=partitionStoredSampleBands G sorted
  let bandRes :=bandComp.val.projection
  let anchors :=bandComp.val.anchors
  have hband :=partitionBands_spec ht S (sorted.map fun r =>(r.source,r.target)) hperm_s hsort_s
  simp only [←partitionStoredSampleBands_reference G S sorted sorted_weights] at hband
  have hperm_a : (bandRes.assigned.map Prod.snd).Perm S.edgeList :=by
    rw [hband.2.1];exact hperm_s
  have hsort_a : bandRes.assigned.Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2)) :=by
    have h :=hsort_s
    rw [←hband.2.1,List.pairwise_map] at h
    exact h
  have assigned_weights : ∀item∈bandComp.val.assigned,item.2.weight=S.w s(item.2.source,item.2.target) :=by
    intro item member
    have h : item.2∈bandComp.val.assigned.map Prod.snd :=List.mem_map.mpr ⟨item,member,rfl⟩
    rw [partitionStoredSampleBands_records] at h
    exact sorted_weights _ h
  let mfComp :=buildStoredSampleMergeForest G S bandComp.val.assigned assigned_weights hperm_a hsort_a
  let mf :=mfComp.val.data
  have hmf :=buildMergeForest_spec S bandRes.assigned hperm_a hsort_a
  have mf_value : mf=(buildMergeForest S bandRes.assigned hperm_a hsort_a).val :=mfComp.val.data_eq
  rw [←mf_value] at hmf
  let tqMfComp :=buildTreeQueries mf.forest
  let tqMf :=tqMfComp.val
  have forest_order : (mfComp.val.selected.map fun r =>(r.source,r.target)).Pairwise
      (fun a b =>S.w s(a.1,a.2)≤S.w s(b.1,b.2)) :=by
    rw [mfComp.val.selected_pairs];exact hmf.2.2.2.1
  have forest_light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((mfComp.val.selected.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y :=by
    rw [mfComp.val.selected_pairs]
    exact hmf.2.2.2.2.2.1
  let qdsComp :=buildAllStoredQuotients G ht S sorted sorted_weights hperm_s hsort_s
    anchors hband.2.2.1 hband.2.2.2.1 mfComp.val.selected mfComp.val.selected_weights forest_order forest_light
  let qds :=qdsComp.val
  have count : records.length=S.E.card :=by
    simpa only [List.length_map,S.edgeList_length] using input_perm.length_eq
  have sorted_count : sorted.length=S.E.card :=
    (sortStoredSampleRecords_perm G records).length_eq.trans count
  have selected_count : mfComp.val.selected.length≤G.t :=by
    have h:=congrArg List.length mfComp.val.selected_pairs
    simp only [List.length_map] at h
    exact h.le.trans hmf.2.2.2.2.1
  have hu2 : 2≤uParam G.t :=uParam_ge_two ht
  have edges_square : S.E.card≤G.t*G.t :=by
    have sub : S.E⊆Finset.univ.image (fun p : Fin G.t×Fin G.t =>s(p.1,p.2)) :=by
      intro e member
      obtain ⟨pair,_,rfl⟩:=(S.mem_E_iff e).mp member
      exact Finset.mem_image.mpr ⟨pair,Finset.mem_univ _,rfl⟩
    calc S.E.card≤(Finset.univ.image (fun p : Fin G.t×Fin G.t =>s(p.1,p.2))).card :=Finset.card_le_card sub
      _≤(Finset.univ : Finset (Fin G.t×Fin G.t)).card :=Finset.card_image_le
      _=G.t*G.t :=by simp
  have clog_edges : Nat.clog 2 (S.E.card+2)≤2*uParam G.t :=by
    have bound : G.t+2≤2^uParam G.t :=Nat.le_pow_clog (by norm_num : 1<2) (G.t+2)
    have square:=Nat.pow_le_pow_left bound 2
    rw [←pow_mul,mul_comm (uParam G.t) 2] at square
    exact Nat.clog_le_of_le_pow (by nlinarith : S.E.card+2≤2^(2*uParam G.t))
  have hc1 :=sortStoredSampleRecords_cost G records
  rw [count] at hc1
  have hc1' : sortComp.cost≤6*(S.E.card*uParam G.t) :=by
    change sortComp.cost≤_ at hc1
    nlinarith only [hc1,Nat.mul_le_mul_right S.E.card clog_edges]
  have hc2 :=partitionStoredSampleBands_cost G sorted
  rw [sorted_count] at hc2
  have exponent_bound:=StoredSampleReference.two_clog_four_t_le ht
  have factor : 5*Nat.clog 2 (4*G.t)+11≤16*uParam G.t :=by omega
  have hc2' : bandComp.cost≤16*(S.E.card*uParam G.t)+20*uParam G.t :=by
    change bandComp.cost≤_ at hc2
    nlinarith only [hc2,Nat.mul_le_mul_right S.E.card factor,exponent_bound,hu2]
  have hc3 :=buildStoredSampleMergeForest_cost G S bandComp.val.assigned assigned_weights hperm_a hsort_a
  have log_t : Nat.clog 2 (G.t+1)≤uParam G.t :=Nat.clog_mono_right 2 (by omega)
  have hc3' : mfComp.cost≤22*S.E.card+27*G.t+2*(G.t*uParam G.t)+1 :=by
    change mfComp.cost≤_ at hc3
    nlinarith only [hc3,Nat.mul_le_mul_left (2*G.t) log_t]
  have hc4 :=buildTreeQueries_cost_le mf.forest
  change tqMfComp.cost≤(1100*treeQueryOverhead)*(2*G.t+1) at hc4
  have hc5 :=buildAllStoredQuotients_cost_le G ht S sorted sorted_weights hperm_s hsort_s
    anchors hband.2.2.1 hband.2.2.2.1 mfComp.val.selected mfComp.val.selected_weights
    forest_order forest_light hband.1 selected_count
  change qdsComp.cost≤610*(G.t+S.E.card)*uParam G.t at hc5
  have u_le_cube : uParam G.t≤(uParam G.t)^3 :=by
    calc uParam G.t=(uParam G.t)^1 :=by simp
      _≤(uParam G.t)^3 :=Nat.pow_le_pow_right (by omega) (by norm_num)
  have eight_le_cube : 8≤(uParam G.t)^3 :=by
    exact (show 8=(2:ℕ)^3 by rfl) ▸ Nat.pow_le_pow_left hu2 3
  have linear_term :=Nat.mul_le_mul_left (G.t+S.E.card) u_le_cube
  have base_term :=Nat.mul_le_mul_left (G.t+S.E.card) eight_le_cube
  have setup_term : uParam G.t≤(G.t+S.E.card)*uParam G.t :=by
    simpa only [one_mul] using Nat.mul_le_mul_right (uParam G.t) (show 1≤G.t+S.E.card by omega)
  let nonquery :=sortComp.cost+bandComp.cost+mfComp.cost+qdsComp.cost
  have pure_bound : nonquery+1100*(2*G.t+1)≤3000*((G.t+S.E.card)*(uParam G.t)^3) :=by
    dsimp only [nonquery]
    nlinarith only [hc1',hc2',hc3',hc5,linear_term,base_term,setup_term,ht,Nat.zero_le S.E.card]
  have scaled :=Nat.mul_le_mul_left treeQueryOverhead pure_bound
  have padding : nonquery≤treeQueryOverhead*nonquery :=by
    simpa only [one_mul] using Nat.mul_le_mul_right nonquery treeQueryOverhead_pos
  have total_cost : (buildStoredSamplePreprocessing G ht S records input_perm input_weights).cost=
      sortComp.cost+bandComp.cost+mfComp.cost+tqMfComp.cost+qdsComp.cost :=by
    simp only [buildStoredSamplePreprocessing,Comp.cost,List.length_append]
    rfl
  rw [total_cost]
  dsimp only [nonquery] at scaled padding
  nlinarith only [scaled,padding,hc4]

end SSSP.Routing
