import SSSP.Local.ClassOrderReconstruction

/-! Actual class ordering avoids the global real comparison-sort term. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildClassedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (hn : 1 ≤ n) :
    (buildClassedJoinForest source).cost ≤ 2*grid.len+119*source.length+
      3*n*ufB1 n+40*n+1+1100*treeQueryOverhead*(n+source.length+1) := by
  let ordered:=storedBucketOrder ClassifiedJoinRecord.classID source
  let records:=copyRoundedClassRecords ordered.val
  let leaves:=buildEnumeratedKruskalLeaves records.val
  let events:=enumerateKruskalEvents records.val
  have hfloor : ∀e∈events.val,∀r,(leaves.val r).val < e.node.val :=by
    rw [buildEnumeratedKruskalLeaves_val]
    exact enumerateKruskalEvents_leaf_floor records.val
  let index:=buildKruskalMergeIndex leaves.val events.val (enumerateKruskalEvents_order records.val) hfloor
  have ho:=storedBucketOrder_cost ClassifiedJoinRecord.classID source
  have hor : ordered.val.length=source.length :=(storedBucketOrder_perm ClassifiedJoinRecord.classID source).length_eq
  have hr : records.val.length=source.length :=by
    change (copyRoundedClassRecords ordered.val).val.length=_
    rw [copyRoundedClassRecords_val,List.length_map,hor]
  have hrc:=copyRoundedClassRecords_cost ordered.val
  have hl:=buildEnumeratedKruskalLeaves_cost records.val
  have he:=enumerateKruskalEvents_cost records.val
  have hel : events.val.length=records.val.length :=enumerateKruskalEvents_length records.val
  have hi:=buildKruskalMergeIndex_cost leaves.val events.val hn
    (enumerateKruskalEvents_order records.val) hfloor
  change index.cost ≤ 71*events.val.length+3*n*ufB1 n+9*n+29*(n+records.val.length)+1+
    1100*treeQueryOverhead*(n+records.val.length+1) at hi
  simp only [hel,hr] at hi
  unfold buildClassedJoinForest
  simp only [Comp.cost,List.length_append]
  change ordered.cost+records.cost+leaves.cost+events.cost+index.cost ≤ _
  change ordered.cost=2*grid.len+6*source.length at ho
  change records.cost=7*ordered.val.length at hrc
  change leaves.cost=2*n at hl
  change events.cost=6*records.val.length at he
  simp only [treeQueryOverhead] at hi ⊢
  omega

structure WindowClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (inputs : List (WindowedJoinRecord grid n)) where
  events : List (ClassifiedJoinRecord grid n)
  originals_eq : events.map ClassifiedJoinRecord.original=inputs.map WindowedJoinRecord.original
  forest : ClassedJoinForest events

noncomputable def buildWindowClassedJoinForest {grid : DoublingGrid} {n : ℕ}
    (inputs : List (WindowedJoinRecord grid n)) : Comp (WindowClassedJoinForest inputs) :=
  let classified:=classifyWindowedJoinRecords grid inputs
  let forest:=buildClassedJoinForest classified.val
  { val := {
      events :=classified.val
      originals_eq :=classifyWindowedJoinRecords_originals grid inputs
      forest :=forest.val }
    trace :=classified.trace++forest.trace }

theorem buildWindowClassedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    (inputs : List (WindowedJoinRecord grid n)) (hn : 1 ≤ n) (width : ℕ)
    (hw : ∀e∈inputs,e.hi-e.lo ≤ width) :
    (buildWindowClassedJoinForest inputs).cost ≤ 2*grid.len+
      (147+32*(Nat.clog 2 (width+2)+1))*inputs.length+
      3*n*ufB1 n+40*n+1+1100*treeQueryOverhead*(n+inputs.length+1) := by
  let classified:=classifyWindowedJoinRecords grid inputs
  let forest:=buildClassedJoinForest classified.val
  have hc:=classifyWindowedJoinRecords_cost grid inputs width hw
  have hf:=buildClassedJoinForest_cost classified.val hn
  have hl : classified.val.length=inputs.length :=by
    have hh:=congrArg List.length (classifyWindowedJoinRecords_originals grid inputs)
    simpa only [List.length_map] using hh
  change classified.cost ≤ _ at hc
  change forest.cost ≤ _ at hf
  simp only [hl] at hf
  unfold buildWindowClassedJoinForest
  simp only [Comp.cost,List.length_append]
  change classified.cost+forest.cost ≤ _
  nlinarith

end SSSP.Local
