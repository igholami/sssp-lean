import SSSP.Primitives.DenseComponentPartition

/-! Erased correspondence between dense component IDs produced from equivalent
connectivity relations. This never introduces a runtime relabeling pass. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace DenseComponentPartition
variable {n : ℕ} {leftEdges rightEdges : List (Fin n×Fin n)}
    (left : DenseComponentPartition leftEdges) (right : DenseComponentPartition rightEdges)

noncomputable def idEquiv (same : ∀u v,left.part u=left.part v ↔ right.part u=right.part v) :
    Fin left.size≃Fin right.size where
  toFun := fun p =>right.part (left.representative p)
  invFun := fun p =>left.part (right.representative p)
  left_inv := by
    intro p
    have h := (same (right.representative (right.part (left.representative p))) (left.representative p)).mpr
      (right.representative_part (right.part (left.representative p)))
    exact h.trans (left.representative_part p)
  right_inv := by
    intro p
    have h := (same (left.representative (left.part (right.representative p))) (right.representative p)).mp
      (left.representative_part (left.part (right.representative p)))
    exact h.trans (right.representative_part p)

 theorem idEquiv_part (same : ∀u v,left.part u=left.part v ↔ right.part u=right.part v) (v : Fin n) :
    left.idEquiv right same (left.part v)=right.part v :=
  (same (left.representative (left.part v)) v).mp (left.representative_part (left.part v))
end DenseComponentPartition
end SSSP.Primitives
