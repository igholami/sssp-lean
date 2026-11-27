import SSSP.Local.LocalJoinReconstruction

/-! Actual rooted reconstruction forest, retaining its source record array and
returned merge heights. The supplied record computation is sequenced once. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

structure RecordedJoinForest (n : ℕ) where
  records : List (LocalJoinRecord n)
  merges : KruskalMergeState n (n+(sortLocalJoinRecords records).val.length)
  forest : RootedForest (n+(sortLocalJoinRecords records).val.length)
  parent_eq : forest.parent=merges.parent
  merges_eq : merges=(buildLocalJoinKruskal records).val

noncomputable def buildRecordedJoinForest {n : ℕ} (records : Comp (List (LocalJoinRecord n))) :
    Comp (RecordedJoinForest n) := by
  let merges := buildLocalJoinKruskal records.val
  let size := n+(sortLocalJoinRecords records.val).val.length
  let rank : Fin size → ℕ := fun v=>size-v.val
  have hp := buildLocalJoinKruskal_parents records.val
  have hr : ∀v p,merges.val.parent v=some p → rank p<rank v := by
    intro v p h
    have hh := hp v p h
    have hv : v.val<size := v.isLt
    have hq : p.val<size := p.isLt
    dsimp only [rank]
    omega
  let forest := buildRankedForest merges.val.parent rank hr
  exact ⟨{
    records := records.val
    merges := merges.val
    forest := forest.val
    parent_eq := rfl
    merges_eq := rfl
  },records.trace++merges.trace++forest.trace⟩

 theorem RecordedJoinForest.threshold {n : ℕ} (output : RecordedJoinForest n)
    (hn : ∀e∈output.records,0≤e.2.2) (u v : Fin n) (W : ℝ) (hW : 0≤W) :
    forestBottleneckValue output.forest output.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords output.records).val) u v≤(W:WithTop ℝ) ↔
    Relation.ReflTransGen (symmetricThresholdRecordEdge output.records W) u v := by
  have hparent : output.forest.parent=(buildLocalJoinKruskal output.records).val.parent :=
    output.parent_eq.trans (congrArg KruskalMergeState.parent output.merges_eq)
  simpa only [output.merges_eq] using
    buildLocalJoinKruskal_record_threshold output.records hn output.forest hparent u v W hW

 theorem buildRecordedJoinForest_cost {n : ℕ} (records : Comp (List (LocalJoinRecord n))) (hn : 1≤n) :
    (buildRecordedJoinForest records).cost≤records.cost+
      (3*Nat.clog 2 (records.val.length+2)*records.val.length+106*records.val.length+
        3*n*ufB1 n+40*n+1) := by
  have hm := buildLocalJoinKruskal_cost records.val hn
  have hsize := sortLocalJoinRecords_length records.val
  unfold buildRecordedJoinForest
  simp only [Comp.cost,List.length_append]
  have hf := buildRankedForest_cost
    (buildLocalJoinKruskal records.val).val.parent
    (fun v : Fin (n+(sortLocalJoinRecords records.val).val.length)=>
      n+(sortLocalJoinRecords records.val).val.length-v.val)
    (by intro v p h; have hh := buildLocalJoinKruskal_parents records.val v p h; omega)
  simp only [Comp.cost] at hm hf ⊢
  omega

end SSSP.Local
