import SSSP.Local.SortedJoinRecordValues
import SSSP.Local.RecordedJoinForest

/-! Construct a recorded forest from an actual already ordered event stream.
The implementation enumerates events and runs union-find directly. A value-only
identity with the reference sort supplies its erased representation certificate;
the numeric merge/parent/height arrays come from this actual sort-free run. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

structure SortedRecordForestData {n : ℕ} (records : List (LocalJoinRecord n)) where
  merges : KruskalMergeState n (n+records.length)
  forest : RootedForest (n+records.length)
  parent_eq : forest.parent=merges.parent
  merges_eq : merges=(buildKruskalMerges (buildEnumeratedKruskalLeaves records).val
    (enumerateKruskalEvents records).val).val

noncomputable def buildSortedRecordForestData {n : ℕ} (records : List (LocalJoinRecord n)) :
    Comp (SortedRecordForestData records) :=by
  let leaves:=buildEnumeratedKruskalLeaves records
  let events:=enumerateKruskalEvents records
  let merges:=buildKruskalMerges leaves.val events.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val<e.node.val :=by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records
  have hp:=buildKruskalMerges_parents leaves.val events.val (enumerateKruskalEvents_order records) hfloor
  let rank : Fin (n+records.length)→ℕ:=fun v=>n+records.length-v.val
  have hr : ∀v p,merges.val.parent v=some p → rank p<rank v :=by
    intro v p h
    have hh:=hp v p h
    have hv:=v.isLt
    have hq:=p.isLt
    dsimp only [rank]
    omega
  let forest:=buildRankedForest merges.val.parent rank hr
  exact {
    val:={merges:=merges.val,forest:=forest.val,parent_eq:=rfl,merges_eq:=rfl}
    trace:=leaves.trace++events.trace++merges.trace++forest.trace }

/-- Transport only the certified stored data. In particular this adapter never
computes the reference merge state as an output field. -/
def recordedJoinForestOfOrder {n : ℕ} {records ordered : List (LocalJoinRecord n)}
    (horder : ordered=(sortLocalJoinRecords records).val)
    (stored : SortedRecordForestData ordered) : RecordedJoinForest n :=by
  subst ordered
  exact {
    records:=records
    merges:=stored.merges
    forest:=stored.forest
    parent_eq:=stored.parent_eq
    merges_eq:=by
      change stored.merges=(buildKruskalMerges
        (buildEnumeratedKruskalLeaves (sortLocalJoinRecords records).val).val
        (enumerateKruskalEvents (sortLocalJoinRecords records).val).val).val
      exact stored.merges_eq }

@[simp] theorem recordedJoinForestOfOrder_records {n : ℕ} {records ordered : List (LocalJoinRecord n)}
    (horder : ordered=(sortLocalJoinRecords records).val)
    (stored : SortedRecordForestData ordered) : (recordedJoinForestOfOrder horder stored).records=records :=by
  subst ordered
  rfl

theorem recordedJoinForestOfOrder_width {n : ℕ} {records ordered : List (LocalJoinRecord n)}
    (horder : ordered=(sortLocalJoinRecords records).val)
    (stored : SortedRecordForestData ordered) :
    n+ordered.length=n+(sortLocalJoinRecords (recordedJoinForestOfOrder horder stored).records).val.length :=
  (congrArg (fun values : List (LocalJoinRecord n)=>n+values.length) horder).trans
    (congrArg (fun values : List (LocalJoinRecord n)=>n+(sortLocalJoinRecords values).val.length)
      (recordedJoinForestOfOrder_records horder stored).symm)

theorem recordedJoinForestOfOrder_height {n : ℕ} {records ordered : List (LocalJoinRecord n)}
    (horder : ordered=(sortLocalJoinRecords records).val)
    (stored : SortedRecordForestData ordered) (u : Fin (n+ordered.length)) :
    (recordedJoinForestOfOrder horder stored).merges.height
      (Fin.cast (recordedJoinForestOfOrder_width horder stored) u)=stored.merges.height u :=by
  subst ordered
  rfl

noncomputable def buildSortedRecordedJoinForest {n : ℕ} (records : Comp (List (LocalJoinRecord n)))
    (hs : records.val.Pairwise (fun a b=>a.2.2≤b.2.2)) : Comp (RecordedJoinForest n) :=
  let stored:=buildSortedRecordForestData records.val
  { val:=recordedJoinForestOfOrder (sortLocalJoinRecords_eq_self records.val hs).symm stored.val
    trace:=records.trace++stored.trace }

@[simp] theorem buildSortedRecordedJoinForest_records {n : ℕ} (records : Comp (List (LocalJoinRecord n)))
    (hs : records.val.Pairwise (fun a b=>a.2.2≤b.2.2)) :
    (buildSortedRecordedJoinForest records hs).val.records=records.val :=by
  simp only [buildSortedRecordedJoinForest,recordedJoinForestOfOrder_records]

 theorem buildSortedRecordForestData_cost {n : ℕ} (records : List (LocalJoinRecord n)) (hn : 1≤n) :
    (buildSortedRecordForestData records).cost≤106*records.length+3*n*ufB1 n+40*n+1 :=by
  let leaves:=buildEnumeratedKruskalLeaves records
  let events:=enumerateKruskalEvents records
  let merges:=buildKruskalMerges leaves.val events.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val<e.node.val :=by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records
  have hp:=buildKruskalMerges_parents leaves.val events.val (enumerateKruskalEvents_order records) hfloor
  let rank : Fin (n+records.length)→ℕ:=fun v=>n+records.length-v.val
  have hr : ∀v p,merges.val.parent v=some p → rank p<rank v :=by
    intro v p h
    have hh:=hp v p h
    have hv:=v.isLt
    have hq:=p.isLt
    dsimp only [rank]
    omega
  let forest:=buildRankedForest merges.val.parent rank hr
  have hl:=buildEnumeratedKruskalLeaves_cost records
  have he:=enumerateKruskalEvents_cost records
  have hm:=buildKruskalMerges_cost leaves.val events.val hn
  have hf:=buildRankedForest_cost merges.val.parent rank hr
  change leaves.cost=2*n at hl
  change events.cost=6*records.length at he
  change merges.cost≤71*events.val.length+3*n*ufB1 n+9*n+2*(n+records.length) at hm
  have hel : events.val.length=records.length :=enumerateKruskalEvents_length records
  rw [hel] at hm
  change forest.cost≤27*(n+records.length)+1 at hf
  unfold buildSortedRecordForestData
  simp only [Comp.cost,List.length_append]
  change leaves.cost+events.cost+merges.cost+forest.cost≤_
  omega

 theorem buildSortedRecordedJoinForest_cost {n : ℕ} (records : Comp (List (LocalJoinRecord n)))
    (hs : records.val.Pairwise (fun a b=>a.2.2≤b.2.2)) (hn : 1≤n) :
    (buildSortedRecordedJoinForest records hs).cost≤records.cost+
      (106*records.val.length+3*n*ufB1 n+40*n+1) :=by
  have hc:=buildSortedRecordForestData_cost records.val hn
  unfold buildSortedRecordedJoinForest
  simp only [Comp.cost,List.length_append]
  change records.cost+(buildSortedRecordForestData records.val).cost≤records.cost+
    (106*records.val.length+3*n*ufB1 n+40*n+1)
  exact Nat.add_le_add_left hc records.cost

end SSSP.Local
