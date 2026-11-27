import SSSP.Routing.StoredSampleDistribution

/-! Semantic uniform-sample law and actual retained-record sampler cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem storedRoundSampleRecords_spec (G : PivotGraph) (U : List (Fin G.M))
    (simple : SimpleEdgeList G U) (k : ℕ) (range : k≤U.length) (positive : 1≤U.length) :
    let U_E : Finset (Sym2 (Fin G.t)) :=(U.map fun e =>s(G.u e,G.v e)).toFinset
    LVComp.AlwaysCorrect (sampleStoredRecords G U k range) (fun R =>
      (R.paperGraph simple).E⊆U_E ∧ (R.paperGraph simple).E.card=k ∧
        (R.paperGraph simple).w=storedRoundSimpleEdgeWeight G U) ∧
    LVComp.pmfMap (fun R : StoredSampleRecords G U k =>(R.paperGraph simple).E)
      (valPMF (sampleStoredRecords G U k range))=
      uniformPowersetCardPMF U_E k (by
        have count : U_E.card=U.length :=by rw [List.toFinset_card_of_nodup simple,List.length_map]
        rw [count];exact range) ∧
    LVComp.expectedCost (sampleStoredRecords G U k range)≤88*(U.length : ENNReal) :=by
  refine ⟨?_,?_,?_⟩
  · intro output supported
    refine ⟨?_,output.val.paperGraph_size simple,rfl⟩
    intro pair member
    change pair∈(output.val.records.map fun r =>s(r.source,r.target)).toFinset at member
    obtain ⟨record,record_member,pair_eq⟩ :=List.mem_map.mp (List.mem_toFinset.mp member)
    rw [←pair_eq]
    obtain ⟨source,target,_,original⟩ :=output.val.fields record record_member
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨record.original,original,by rw [source,target]⟩)
  · have composition :
        LVComp.pmfMap (fun R : StoredSampleRecords G U k =>(R.paperGraph simple).E)
          (valPMF (sampleStoredRecords G U k range))=
        LVComp.pmfMap (fun S : SampleGraph G.t =>S.E)
          (LVComp.pmfMap (fun R : StoredSampleRecords G U k =>R.paperGraph simple)
            (valPMF (sampleStoredRecords G U k range))) :=by
      simp only [LVComp.pmfMap,PMF.bind_bind,PMF.pure_bind]
    rw [composition,sampleStoredRecords_paperGraph_valPMF]
    exact (storedRoundSampleGraph_spec G U simple k range).2.1
  · have hp : (1:ENNReal)≤U.length :=by exact_mod_cast positive
    calc LVComp.expectedCost (sampleStoredRecords G U k range)≤70*(U.length : ENNReal)+18 :=sampleStoredRecords_expectedCost G U k range
      _≤70*(U.length : ENNReal)+18*(U.length : ENNReal) :=
        add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show (0:ENNReal)≤18 from zero_le))
      _=88*(U.length : ENNReal) :=by ring


end SSSP.Routing
