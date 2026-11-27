import SSSP.Routing.StoredSamplePaperGraph
import SSSP.Routing.SampleAndPrune

/-! The retained-record sampler has exactly the paper sampler's graph-value
distribution. Its own executed trace has a separate proved cost bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem sampleGraph_ext {t : ℕ} (A B : SampleGraph t)
    (hE : A.E=B.E) (hw : A.w=B.w) (he : A.edgeList=B.edgeList) : A=B :=by
  cases A with
  | mk baseA listA nodupA membersA =>
    cases B with
    | mk baseB listB nodupB membersB =>
      cases baseA with
      | mk edgesA looplessA weightsA positiveA =>
        cases baseB with
        | mk edgesB looplessB weightsB positiveB =>
          dsimp only at hE hw he
          subst edgesB weightsB listB
          rfl

private theorem sampleEdgesLV_valPMF_array (G : PivotGraph) (input : Array (Fin G.M))
    (simple : SimpleEdgeList G input.toList) (k : ℕ) (range : k≤ input.size) :
    valPMF (sampleEdgesLV G input.toList simple k (by simpa only [Array.length_toList] using range))=
      (uniformPermPMF input.size).bind (fun permutation =>PMF.pure
        ((buildStoredSampleRecords G input.toList ⟨input,rfl⟩ permutation k range).val.paperGraph simple)) :=by
  unfold sampleEdgesLV
  simp only [valPMF_seq,valPMF_uniformPerm,Array.length_toList,valPMF_ofComp,Comp.emitN_val]
  apply congrArg (fun f =>(uniformPermPMF input.size).bind f)
  funext permutation
  congr 1
  apply sampleGraph_ext
  all_goals simp only [StoredSampleRecords.paperGraph,buildStoredSampleRecords,readSampleRecordList_val,
    List.map_map,Function.comp_def,sampledEdgeSpec,Fin.castLE,Array.getElem_toList,
    StoredSampleRecords.paperWeight]
  funext pair
  rfl

private theorem storedSample_input_distribution (G : PivotGraph) (edges : List (Fin G.M))
    (simple : SimpleEdgeList G edges) (k : ℕ) (range : k≤ edges.length)
    (input : {out : Array (Fin G.M) //out.toList=edges}) (inputRange : k≤ input.val.size) :
    LVComp.pmfMap (fun out : StoredSampleRecords G edges k =>out.paperGraph simple)
      (valPMF (LVComp.seq (uniformPermutationCache input.val.size) fun permutation =>
        LVComp.ofComp (buildStoredSampleRecords G edges input permutation k inputRange)))=
      valPMF (sampleEdgesLV G edges simple k range) :=by
  rcases input with ⟨input,input_eq⟩
  subst edges
  rw [valPMF_seq,uniformPermutationCache_valPMF]
  simp only [LVComp.pmfMap,PMF.bind_bind,valPMF_ofComp,PMF.pure_bind]
  exact (sampleEdgesLV_valPMF_array G input simple k inputRange).symm

theorem sampleStoredRecords_paperGraph_valPMF (G : PivotGraph) (edges : List (Fin G.M))
    (simple : SimpleEdgeList G edges) (k : ℕ) (range : k≤ edges.length) :
    LVComp.pmfMap (fun out : StoredSampleRecords G edges k =>out.paperGraph simple)
      (valPMF (sampleStoredRecords G edges k range))=
      valPMF (sampleEdgesLV G edges simple k range) :=by
  unfold sampleStoredRecords
  rw [valPMF_seq,valPMF_ofComp,PMF.pure_bind]
  exact storedSample_input_distribution G edges simple k range (buildSampleInput edges).val _
end SSSP.Routing
