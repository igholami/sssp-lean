import SSSP.Local.ClassedJoinForestQueryExt
import SSSP.Primitives.FiniteRecordConnectivity

/-! Exact query transport requires only equivalence of original weighted-record
paths at all positive thresholds. Finiteness also transports disconnectedness. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildClassedJoinForest_query_top_iff {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u v : Fin n) :
    ((buildClassedJoinForest source).val.index.query u v).val=⊤ ↔
      ¬ufEquiv ((source.map ClassifiedJoinRecord.original).map (fun r =>UFOp.union r.1 r.2.1)) u v := by
  let out := (buildClassedJoinForest source).val
  have ht : (out.index.query u v).val=⊤ ↔ out.index.forest.lca (out.index.leaf u) (out.index.leaf v)=none := by
    rw [KruskalMergeIndex.query_val]
    cases hc : out.index.forest.lca (out.index.leaf u) (out.index.leaf v) <;> simp [forestBottleneckValue,hc]
  have hconn : out.index.forest.sameComponent (out.index.leaf u) (out.index.leaf v) ↔
      ufEquiv ((source.map ClassifiedJoinRecord.original).map (fun r =>UFOp.union r.1 r.2.1)) u v := by
    simpa only [out,List.map_map,Function.comp_def] using buildClassedJoinForest_connected source u v
  exact ht.trans ((out.index.forest.lca_eq_none_iff _ _).trans (not_congr hconn))

 theorem buildClassedJoinForest_query_eq_of_original_paths {grid : DoublingGrid} {n m : ℕ}
    (left : List (ClassifiedJoinRecord grid n)) (right : List (ClassifiedJoinRecord grid m))
    (u v : Fin n) (a b : Fin m)
    (paths : ∀W : ℝ,0<W →
      (Relation.EqvGen (strictWeightedRecordEdge (left.map ClassifiedJoinRecord.original) W) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge (right.map ClassifiedJoinRecord.original) W) a b)) :
    ((buildClassedJoinForest left).val.index.query u v).val=
      ((buildClassedJoinForest right).val.index.query a b).val := by
  have hconn : ufEquiv ((left.map ClassifiedJoinRecord.original).map (fun r =>UFOp.union r.1 r.2.1)) u v ↔
      ufEquiv ((right.map ClassifiedJoinRecord.original).map (fun r =>UFOp.union r.1 r.2.1)) a b := by
    rw [recordUnion_exists_strict_threshold,recordUnion_exists_strict_threshold]
    constructor
    · rintro ⟨W,hW,hs⟩
      exact ⟨W,hW,(paths W hW).mp hs⟩
    · rintro ⟨W,hW,hs⟩
      exact ⟨W,hW,(paths W hW).mpr hs⟩
  apply buildClassedJoinForest_query_eq_of_boundaries left right u v a b
  · rw [buildClassedJoinForest_query_top_iff,buildClassedJoinForest_query_top_iff]
    exact not_congr hconn
  · intro i
    exact paths (grid.base i) (grid.base_pos i)
end SSSP.Local
