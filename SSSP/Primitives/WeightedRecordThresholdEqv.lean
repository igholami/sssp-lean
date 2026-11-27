import SSSP.Primitives.KruskalRecordConnectivity

/-! Equivalent directed and symmetric closure presentations of actual record
threshold connectivity. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem symmetricThresholdRecord_connectivity_eqv {n : ℕ}
    (records : List (WeightedMergeRecord n)) (W : ℝ) (u v : Fin n) :
    Relation.ReflTransGen (symmetricThresholdRecordEdge records W) u v ↔
      Relation.EqvGen (thresholdRecordEdge records W) u v := by
  have hrel : symmetricThresholdRecordEdge records W=Relation.SymmGen (thresholdRecordEdge records W) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨w,hmem,hw⟩
      rcases hmem with h|h
      · exact Or.inl ⟨w,h,hw⟩
      · exact Or.inr ⟨w,h,hw⟩
    · rintro (⟨w,hm,hw⟩|⟨w,hm,hw⟩)
      · exact ⟨w,Or.inl hm,hw⟩
      · exact ⟨w,Or.inr hm,hw⟩
  rw [hrel,Relation.EqvGen.reflTransGen_symmGen]

end SSSP.Primitives
