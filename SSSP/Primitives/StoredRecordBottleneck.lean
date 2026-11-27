import SSSP.Primitives.KruskalRecordConnectivity
import SSSP.Primitives.KruskalThresholdCorrectness
import SSSP.Routing.SamplePrimitives

/-! Construct a bottleneck index from retained weighted edge records. Sorting,
fresh merge identifiers, union-find reconstruction, and concrete tree tables
all contribute their actual traces. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredRecordBottleneck {n : ℕ} (records : List (WeightedMergeRecord n)) where
  size : ℕ
  index : KruskalMergeIndex n size
  threshold : ∀ u v (t : ℝ),0≤t →
    ((index.query u v).val≤(t : WithTop ℝ) ↔ Relation.EqvGen (thresholdRecordEdge records t) u v)
  nonneg : ∀ u v,(0 : WithTop ℝ)≤(index.query u v).val

private theorem enumerate_threshold_eqv {n : ℕ} (records : List (WeightedMergeRecord n))
    (t : ℝ) (u v : Fin n) :
    ufEquiv (kruskalUnionOps ((enumerateKruskalEvents records).val.filter
      (fun e => decide (e.weight≤t)))) u v ↔ Relation.EqvGen (thresholdRecordEdge records t) u v := by
  have he : (fun x y => UFOp.union x y∈kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter (fun e => decide (e.weight≤t))))=
      thresholdRecordEdge records t := by
    funext x y
    exact propext (enumerated_threshold_union_mem records t x y)
  unfold ufEquiv
  rw [he]

noncomputable def buildStoredRecordBottleneck {n : ℕ} (records : List (WeightedMergeRecord n))
    (hnonneg : ∀ e∈records,0≤e.2.2) : Comp (StoredRecordBottleneck records) := by
  let sorted := SSSP.Routing.mergeSortComp (fun e : WeightedMergeRecord n => e.2.2) records
  let leaves := buildEnumeratedKruskalLeaves sorted.val
  let events := enumerateKruskalEvents sorted.val
  let index := buildKruskalMergeIndex leaves.val events.val
    (enumerateKruskalEvents_order sorted.val) (by
      rw [buildEnumeratedKruskalLeaves_val]
      exact enumerateKruskalEvents_leaf_floor sorted.val)
  have hs : sorted.val.Perm records := SSSP.Routing.mergeSortComp_perm _ records
  have hn : ∀ e∈sorted.val,0≤e.2.2 := fun e he => hnonneg e (hs.mem_iff.mp he)
  have hw : sorted.val.Pairwise (fun e f => e.2.2≤f.2.2) := SSSP.Routing.mergeSortComp_sorted _ records
  have hf : ∀ e∈events.val,∀r,(leaves.val r).val<e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor sorted.val
  have ht : ∀ u v (t : ℝ),0≤t →
      ((index.val.query u v).val≤(t : WithTop ℝ) ↔ Relation.EqvGen (thresholdRecordEdge records t) u v) := by
    intro u v t hpos
    have hq := buildKruskalMergeIndex_threshold leaves.val (by
        rw [buildEnumeratedKruskalLeaves_val]
        exact enumeratedKruskalLeaf_injective sorted.val) events.val
      (enumerateKruskalEvents_order sorted.val)
      (enumerateKruskalEvents_weight_order sorted.val hw)
      (enumerateKruskalEvents_nonneg sorted.val hn) hf u v t hpos
    have hbase : thresholdRecordEdge sorted.val t=thresholdRecordEdge records t := by
      funext x y
      apply propext
      simp only [thresholdRecordEdge,hs.mem_iff]
    exact hq.trans ((enumerate_threshold_eqv sorted.val t u v).trans (by rw [hbase]))
  exact {
    val := {
      size := n+sorted.val.length
      index := index.val
      threshold := ht
      nonneg := buildKruskalMergeIndex_query_nonneg leaves.val events.val
        (enumerateKruskalEvents_order sorted.val) hf (enumerateKruskalEvents_nonneg sorted.val hn) }
    trace := sorted.trace++leaves.trace++events.trace++index.trace }

@[simp] theorem buildStoredRecordBottleneck_size {n : ℕ}
    (records : List (WeightedMergeRecord n)) (hnonneg : ∀e∈records,0≤e.2.2) :
    (buildStoredRecordBottleneck records hnonneg).val.size=n+records.length := by
  change n+(SSSP.Routing.mergeSortComp (fun e : WeightedMergeRecord n =>e.2.2) records).val.length=_
  rw [(SSSP.Routing.mergeSortComp_perm _ records).length_eq]

theorem buildStoredRecordBottleneck_cost {n : ℕ} (records : List (WeightedMergeRecord n))
    (hnonneg : ∀ e∈records,0≤e.2.2) (hn : 1≤n) :
    (buildStoredRecordBottleneck records hnonneg).cost≤
      3*Nat.clog 2 (records.length+2)*records.length+106*records.length+
      3*n*ufB1 n+40*n+1+1100*treeQueryOverhead*(n+records.length+1) := by
  let sorted := SSSP.Routing.mergeSortComp (fun e : WeightedMergeRecord n => e.2.2) records
  let leaves := buildEnumeratedKruskalLeaves sorted.val
  let events := enumerateKruskalEvents sorted.val
  have hfloor : ∀ e∈events.val,∀r,(leaves.val r).val<e.node.val := by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor sorted.val
  have hs:=SSSP.Routing.mergeSortComp_cost_le (fun e : WeightedMergeRecord n => e.2.2) records
  have hl : sorted.val.length=records.length := (SSSP.Routing.mergeSortComp_perm _ records).length_eq
  have hi:=buildKruskalMergeIndex_cost leaves.val events.val hn
    (enumerateKruskalEvents_order sorted.val) hfloor
  change (buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order sorted.val) hfloor).cost≤
    71*events.val.length+3*n*ufB1 n+9*n+29*(n+sorted.val.length)+1+
      1100*treeQueryOverhead*(n+sorted.val.length+1) at hi
  have hel : events.val.length=sorted.val.length := enumerateKruskalEvents_length sorted.val
  rw [hel] at hi
  unfold buildStoredRecordBottleneck
  simp only [Comp.cost,List.length_append]
  change sorted.cost+leaves.cost+events.cost+
    (buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order sorted.val) hfloor).cost≤_
  change sorted.cost≤_ at hs
  rw [buildEnumeratedKruskalLeaves_cost,enumerateKruskalEvents_cost]
  simp only [treeQueryOverhead] at hi ⊢
  omega

theorem StoredRecordBottleneck.queryReal_eq {n : ℕ} {records : List (WeightedMergeRecord n)}
    (data : StoredRecordBottleneck records) (metric : Fin n → Fin n → ℝ)
    (hm : ∀ u v,0≤metric u v)
    (ht : ∀ u v (t : ℝ),0≤t →
      (Relation.EqvGen (thresholdRecordEdge records t) u v ↔ metric u v≤t)) (u v : Fin n) :
    (data.index.queryReal u v).val=metric u v := by
  have he := withTop_eq_coe_of_nonneg_threshold (data.index.query u v).val (metric u v)
    (hm u v) (data.nonneg u v) (fun t hp => (data.threshold u v t hp).trans (ht u v t hp))
  rw [KruskalMergeIndex.queryReal_val,he]
  rfl

end SSSP.Primitives
