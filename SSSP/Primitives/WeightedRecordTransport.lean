import SSSP.Primitives.KruskalRecordConnectivity

/-! Connectivity transport for explicitly packed edge records. -/
set_option autoImplicit false
namespace SSSP.Primitives

 def mapWeightedRecords {n m : ℕ} (f : Fin n → Fin m)
    (records : List (WeightedMergeRecord n)) : List (WeightedMergeRecord m) :=
  records.map (fun e => (f e.1,f e.2.1,e.2.2))

theorem thresholdRecordEdge_map {n m : ℕ} (f : Fin n → Fin m)
    (records : List (WeightedMergeRecord n)) (t : ℝ) (x y : Fin n)
    (hxy : thresholdRecordEdge records t x y) :
    thresholdRecordEdge (mapWeightedRecords f records) t (f x) (f y) := by
  obtain ⟨w,he,hw⟩ := hxy
  exact ⟨w,List.mem_map.mpr ⟨(x,y,w),he,rfl⟩,hw⟩

theorem weightedRecordReach_map {n m : ℕ} (f : Fin n → Fin m)
    (records : List (WeightedMergeRecord n)) (t : ℝ) (x y : Fin n)
    (hxy : Relation.EqvGen (thresholdRecordEdge records t) x y) :
    Relation.EqvGen (thresholdRecordEdge (mapWeightedRecords f records) t) (f x) (f y) := by
  induction hxy with
  | rel x y h => exact Relation.EqvGen.rel _ _ (thresholdRecordEdge_map f records t x y h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem weightedRecordReach_pack_iff {n m : ℕ} (f : Fin n → Fin m)
    (g : Fin m → Fin n) (hgf : ∀x,g (f x)=x)
    (records : List (WeightedMergeRecord n)) (t : ℝ) (x y : Fin n) :
    Relation.EqvGen (thresholdRecordEdge (mapWeightedRecords f records) t) (f x) (f y) ↔
    Relation.EqvGen (thresholdRecordEdge records t) x y := by
  constructor
  · intro h
    have hm : mapWeightedRecords g (mapWeightedRecords f records)=records := by
      simp only [mapWeightedRecords,List.map_map]
      conv_rhs => rw [←List.map_id records]
      apply List.map_congr_left
      intro e he
      simp only [Function.comp_apply,hgf,id_eq]
    have hq:=weightedRecordReach_map g _ t _ _ h
    rwa [hm,hgf,hgf] at hq
  · exact weightedRecordReach_map f records t x y

end SSSP.Primitives
