import SSSP.Primitives.KruskalRecordConnectivity

/-! Equivalent directed-generator and symmetric-walk weighted record paths. -/
set_option autoImplicit false
namespace SSSP.Primitives

 theorem thresholdRecord_paths_iff_eqv {n : ℕ} (records : List (WeightedMergeRecord n))
    (W : ℝ) (u v : Fin n) :
    Relation.ReflTransGen (symmetricThresholdRecordEdge records W) u v ↔
      Relation.EqvGen (thresholdRecordEdge records W) u v := by
  have hedge : (fun a b =>UFOp.union a b∈kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter (fun e =>decide (e.weight≤W))))=
      thresholdRecordEdge records W := by
    funext a b
    exact propext (enumerated_threshold_union_mem records W a b)
  apply (enumerated_threshold_connectivity records W u v).symm.trans
  unfold ufEquiv
  rw [hedge]

end SSSP.Primitives
