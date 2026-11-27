import SSSP.Primitives.KruskalEventEnumeration
import SSSP.Primitives.KruskalMergeConnectivity

/-! The actual enumerated event stream generates precisely threshold connectivity
of its supplied weighted records, including loops, repeated records, and ties. -/
set_option autoImplicit false
namespace SSSP.Primitives

/-- Directed edge records retained by a weight threshold. -/
def thresholdRecordEdge {n : ℕ} (records : List (WeightedMergeRecord n))
    (threshold : ℝ) (u v : Fin n) : Prop :=
  ∃ w, (u,v,w) ∈ records ∧ w ≤ threshold

/-- Undirected adjacency represented by the supplied weighted edge records. -/
def symmetricThresholdRecordEdge {n : ℕ} (records : List (WeightedMergeRecord n))
    (threshold : ℝ) (u v : Fin n) : Prop :=
  ∃ w, ((u,v,w) ∈ records ∨ (v,u,w) ∈ records) ∧ w ≤ threshold

theorem enumerated_threshold_union_mem {n : ℕ}
    (records : List (WeightedMergeRecord n)) (threshold : ℝ) (u v : Fin n) :
    UFOp.union u v ∈ kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight ≤ threshold)) ↔
    thresholdRecordEdge records threshold u v := by
  constructor
  · intro h
    obtain ⟨event, he, huv⟩ := List.mem_map.mp h
    obtain ⟨he, hw⟩ := List.mem_filter.mp he
    have hu : event.src = u := by cases huv; rfl
    have hv : event.dst = v := by cases huv; rfl
    refine ⟨event.weight, ?_, of_decide_eq_true hw⟩
    have hm : (event.src,event.dst,event.weight) ∈
        (enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight)) :=
      List.mem_map.mpr ⟨event,he,rfl⟩
    rw [enumerateKruskalEvents_records] at hm
    simpa [hu,hv] using hm
  · rintro ⟨w,hm,hw⟩
    rw [← enumerateKruskalEvents_records records] at hm
    obtain ⟨event,he,hrecord⟩ := List.mem_map.mp hm
    have hu : event.src = u := congrArg Prod.fst hrecord
    have hv : event.dst = v := congrArg (fun r : WeightedMergeRecord n => r.2.1) hrecord
    have hw' : event.weight = w := congrArg (fun r : WeightedMergeRecord n => r.2.2) hrecord
    apply List.mem_map.mpr
    refine ⟨event,List.mem_filter.mpr ⟨he,by simpa [hw'] using hw⟩,?_⟩
    simp [hu,hv]

theorem enumerated_threshold_connectivity {n : ℕ}
    (records : List (WeightedMergeRecord n)) (threshold : ℝ) (u v : Fin n) :
    ufEquiv (kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight ≤ threshold))) u v ↔
    Relation.ReflTransGen (symmetricThresholdRecordEdge records threshold) u v := by
  have hedges : (fun a b => UFOp.union a b ∈ kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight ≤ threshold))) =
      thresholdRecordEdge records threshold := by
    funext a b
    exact propext (enumerated_threshold_union_mem records threshold a b)
  have hsymm : Relation.SymmGen (thresholdRecordEdge records threshold) =
      symmetricThresholdRecordEdge records threshold := by
    funext a b
    apply propext
    constructor
    · intro h
      rcases h with ⟨w,hm,hw⟩ | ⟨w,hm,hw⟩
      · exact ⟨w,Or.inl hm,hw⟩
      · exact ⟨w,Or.inr hm,hw⟩
    · rintro ⟨w,hm,hw⟩
      rcases hm with hm | hm
      · exact Or.inl ⟨w,hm,hw⟩
      · exact Or.inr ⟨w,hm,hw⟩
  unfold ufEquiv
  rw [hedges,← Relation.EqvGen.reflTransGen_symmGen,hsymm]

end SSSP.Primitives
