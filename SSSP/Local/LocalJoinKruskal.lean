import SSSP.Local.LocalJoinEvents
import SSSP.Primitives.KruskalEventEnumeration
import SSSP.Primitives.KruskalThresholdCorrectness
import SSSP.Routing.SamplePrimitives

/-! Actual sorting, fresh identifier assignment, and union-find reconstruction
of a retained local join-record array. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def sortLocalJoinRecords {n : ℕ} (records : List (LocalJoinRecord n)) :=
  SSSP.Routing.mergeSortComp (fun e : LocalJoinRecord n => e.2.2) records

@[simp] theorem sortLocalJoinRecords_length {n : ℕ} (records : List (LocalJoinRecord n)) :
    (sortLocalJoinRecords records).val.length = records.length :=
  (SSSP.Routing.mergeSortComp_perm _ records).length_eq

theorem sortLocalJoinRecords_sorted {n : ℕ} (records : List (LocalJoinRecord n)) :
    (sortLocalJoinRecords records).val.Pairwise (fun a b => a.2.2 ≤ b.2.2) :=
  SSSP.Routing.mergeSortComp_sorted _ records

/-- The output size is derived from the returned sorted array, and all traces
of sorting, leaf copying, event enumeration, and real unions are retained. -/
noncomputable def buildLocalJoinKruskal {n : ℕ} (records : List (LocalJoinRecord n)) :
    Comp (KruskalMergeState n (n + (sortLocalJoinRecords records).val.length)) :=
  let sorted := sortLocalJoinRecords records
  let leaves := buildEnumeratedKruskalLeaves sorted.val
  let events := enumerateKruskalEvents sorted.val
  let merges := buildKruskalMerges leaves.val events.val
  ⟨merges.val,sorted.trace ++ leaves.trace ++ events.trace ++ merges.trace⟩

theorem buildLocalJoinKruskal_parents {n : ℕ} (records : List (LocalJoinRecord n)) :
    MergeParentsIncreasing (buildLocalJoinKruskal records).val := by
  change MergeParentsIncreasing
    (buildKruskalMerges (buildEnumeratedKruskalLeaves _).val (enumerateKruskalEvents _).val).val
  rw [buildEnumeratedKruskalLeaves_val]
  exact buildKruskalMerges_parents _ _ (enumerateKruskalEvents_order _)
    (enumerateKruskalEvents_leaf_floor _)

/-- Exact threshold semantics of the arrays produced by the actual event pass. -/
theorem buildLocalJoinKruskal_threshold {n : ℕ} (records : List (LocalJoinRecord n))
    (hn : ∀ e ∈ records, 0 ≤ e.2.2)
    (F : RootedForest (n + (sortLocalJoinRecords records).val.length))
    (hF : F.parent = (buildLocalJoinKruskal records).val.parent)
    (u v : Fin n) (threshold : ℝ) (ht : 0 ≤ threshold) :
    forestBottleneckValue F (buildLocalJoinKruskal records).val.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords records).val) u v ≤ (threshold : WithTop ℝ) ↔
    ufEquiv (kruskalUnionOps ((enumerateKruskalEvents (sortLocalJoinRecords records).val).val.filter
      fun e => decide (e.weight ≤ threshold))) u v := by
  have hsorted : ∀ e ∈ (sortLocalJoinRecords records).val, 0 ≤ e.2.2 := by
    intro e he
    exact hn e ((SSSP.Routing.mergeSortComp_perm _ records).mem_iff.mp he)
  have heq : (buildLocalJoinKruskal records).val =
      (buildKruskalMerges (enumeratedKruskalLeaf (sortLocalJoinRecords records).val)
        (enumerateKruskalEvents (sortLocalJoinRecords records).val).val).val := by
    simp only [buildLocalJoinKruskal,buildEnumeratedKruskalLeaves_val]
  rw [heq] at hF ⊢
  exact buildKruskalMerges_threshold _ (enumeratedKruskalLeaf_injective _) _
    (enumerateKruskalEvents_order _) (enumerateKruskalEvents_weight_order _
      (sortLocalJoinRecords_sorted _)) (enumerateKruskalEvents_nonneg _ hsorted)
    (enumerateKruskalEvents_leaf_floor _) F hF u v threshold ht

theorem buildLocalJoinKruskal_cost {n : ℕ} (records : List (LocalJoinRecord n)) (hn : 1 ≤ n) :
    (buildLocalJoinKruskal records).cost ≤
      3 * Nat.clog 2 (records.length + 2) * records.length + 79 * records.length +
        3 * n * ufB1 n + 13 * n := by
  have hs := SSSP.Routing.mergeSortComp_cost_le (fun e : LocalJoinRecord n => e.2.2) records
  have hm := buildKruskalMerges_cost
    (buildEnumeratedKruskalLeaves (sortLocalJoinRecords records).val).val
    (enumerateKruskalEvents (sortLocalJoinRecords records).val).val hn
  simp only [enumerateKruskalEvents_length,sortLocalJoinRecords_length] at hm
  simp only [buildLocalJoinKruskal,Comp.cost,List.length_append]
  change (sortLocalJoinRecords records).cost +
    (buildEnumeratedKruskalLeaves _).cost + (enumerateKruskalEvents _).cost +
      (buildKruskalMerges _ _).cost ≤ _
  rw [buildEnumeratedKruskalLeaves_cost,enumerateKruskalEvents_cost]
  have hl := sortLocalJoinRecords_length records
  change (sortLocalJoinRecords records).cost ≤ _ at hs
  omega

end SSSP.Local
