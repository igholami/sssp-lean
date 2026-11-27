import SSSP.Primitives.FiniteRecordConnectivity

/-! Map finite weighted-record paths when each executed record has a certified
path image. Endpoint maps may contract vertices. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

 theorem strictWeightedRecordPaths_map {n m : ℕ}
    (left : List (WeightedMergeRecord n)) (right : List (WeightedMergeRecord m))
    (mapping : Fin n→Fin m) (W : ℝ)
    (images : ∀r∈left,r.2.2<W → Relation.EqvGen (strictWeightedRecordEdge right W) (mapping r.1) (mapping r.2.1))
    {u v : Fin n} (path : Relation.EqvGen (strictWeightedRecordEdge left W) u v) :
    Relation.EqvGen (strictWeightedRecordEdge right W) (mapping u) (mapping v) := by
  induction path with
  | rel u v huv =>
    obtain ⟨w,hm,hw⟩ := huv
    exact images (u,v,w) hm hw
  | refl u => exact Relation.EqvGen.refl _
  | symm u v huv ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w huv hvw ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
end SSSP.Primitives
