import SSSP.Local.LocalJoinKruskal
import SSSP.Local.LocalJoinSemantics
import SSSP.Primitives.KruskalRecordConnectivity

/-! Exact connectivity semantics of actual sorted join reconstruction arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildLocalJoinKruskal_record_threshold {n : ℕ} (records : List (LocalJoinRecord n))
    (hn : ∀ e ∈ records, 0 ≤ e.2.2)
    (F : RootedForest (n + (sortLocalJoinRecords records).val.length))
    (hF : F.parent = (buildLocalJoinKruskal records).val.parent)
    (u v : Fin n) (threshold : ℝ) (ht : 0 ≤ threshold) :
    forestBottleneckValue F (buildLocalJoinKruskal records).val.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords records).val) u v ≤ (threshold : WithTop ℝ) ↔
    Relation.ReflTransGen (symmetricThresholdRecordEdge records threshold) u v := by
  rw [buildLocalJoinKruskal_threshold records hn F hF u v threshold ht,
    enumerated_threshold_connectivity]
  have hr : symmetricThresholdRecordEdge (sortLocalJoinRecords records).val threshold =
      symmetricThresholdRecordEdge records threshold := by
    funext a b
    apply propext
    simp only [symmetricThresholdRecordEdge,sortLocalJoinRecords,
      (SSSP.Routing.mergeSortComp_perm (fun e : LocalJoinRecord n => e.2.2) records).mem_iff]
  rw [hr]

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

theorem localRecordConnectivity_index {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (records : List (LocalJoinRecord k)) (threshold : ℝ) (a b : JoinVertex G T D) :
    Relation.ReflTransGen (symmetricThresholdRecordEdge records threshold) (index a) (index b) ↔
    Relation.ReflTransGen (StoredJoinEdge G T D index records (fun w => w ≤ threshold)) a b := by
  constructor
  · intro h
    have hh := Relation.ReflTransGen.lift index.symm (fun x y hxy => by
      change StoredJoinEdge G T D index records (fun w => w ≤ threshold) (index.symm x) (index.symm y)
      simpa only [StoredJoinEdge,symmetricThresholdRecordEdge,Equiv.apply_symm_apply] using hxy) _ _ h
    change Relation.ReflTransGen
      (StoredJoinEdge G T D index records (fun w => w ≤ threshold))
      (index.symm (index a)) (index.symm (index b)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact Relation.ReflTransGen.lift index (fun x y hxy => hxy) _ _ h

/-- The actual reconstruction arrays represent precisely the directed threshold
SCCs once their source event array has the checked join-edge semantics. -/
theorem buildLocalJoinKruskal_scc {k : ℕ} (hmst : T.IsMST)
    (index : JoinVertex G T D ≃ Fin k) (records : List (LocalJoinRecord k))
    (hn : ∀ e ∈ records, 0 ≤ e.2.2)
    (F : RootedForest (k + (sortLocalJoinRecords records).val.length))
    (hF : F.parent = (buildLocalJoinKruskal records).val.parent)
    (threshold : ℝ) (ht : 0 ≤ threshold)
    (he : ∀ a b, StoredJoinEdge G T D index records (fun w => w ≤ threshold) a b ↔
      JoinEdge G T D (fun w => w ≤ threshold) a b)
    (x y : RadialParams.StateVertex (localRadialParams G T D)) :
    forestBottleneckValue F (buildLocalJoinKruskal records).val.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords records).val)
      (index (.inl x)) (index (.inl y)) ≤ (threshold : WithTop ℝ) ↔
      DirThresholdSCC G T D (fun w => w ≤ threshold) x y := by
  rw [buildLocalJoinKruskal_record_threshold records hn F hF _ _ threshold ht,
    localRecordConnectivity_index G T D index records threshold (.inl x) (.inl y)]
  have hr : StoredJoinEdge G T D index records (fun w => w ≤ threshold) =
      JoinEdge G T D (fun w => w ≤ threshold) := by
    funext a b
    exact propext (he a b)
  rw [hr]
  exact threshold_join_iff_scc G T hmst D ht (fun hle hbound => hle.trans hbound) x y

end SSSP.Local
