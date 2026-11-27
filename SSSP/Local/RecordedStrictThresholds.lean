import SSSP.Local.RecordedJoinForest
import SSSP.Local.RoundedForestHeights

/-! Strict threshold semantics of the actual recorded merge forest. A finite
strict path has a common nonnegative weight bound below the threshold. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 def strictSymmetricThresholdRecordEdge {n : ℕ} (records : List (LocalJoinRecord n))
    (threshold : ℝ) (u v : Fin n) : Prop :=
  ∃w,((u,v,w)∈records ∨(v,u,w)∈records) ∧w<threshold

 theorem strictRecordPath_bounded {n : ℕ} (records : List (LocalJoinRecord n))
    (threshold : ℝ) (hpos : 0<threshold) (u v : Fin n)
    (path : Relation.ReflTransGen (strictSymmetricThresholdRecordEdge records threshold) u v) :
    ∃W : ℝ,0≤W ∧W<threshold ∧Relation.ReflTransGen (symmetricThresholdRecordEdge records W) u v :=by
  induction path with
  | refl =>exact ⟨0,le_rfl,hpos,.refl⟩
  | @tail b c path edge ih =>
    obtain ⟨W,hW,hWT,hpath⟩:=ih
    obtain ⟨w,hm,hw⟩:=edge
    refine ⟨max W w,hW.trans (le_max_left _ _),max_lt hWT hw,?_⟩
    have hp : Relation.ReflTransGen (symmetricThresholdRecordEdge records (max W w)) u b :=
      Relation.ReflTransGen.lift' id (fun a b h=>by
        obtain ⟨weight,he,hweight⟩:=h
        exact Relation.ReflTransGen.single ⟨weight,he,hweight.trans (le_max_left _ _)⟩) _ _ hpath
    exact Relation.ReflTransGen.tail hp ⟨w,hm,le_max_right _ _⟩

 theorem RecordedJoinForest.strict_threshold {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0≤r.2.2) (u v : Fin n) (threshold : ℝ) (hpos : 0<threshold) :
    forestBottleneckValue source.forest source.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val) u v<(threshold : WithTop ℝ) ↔
      Relation.ReflTransGen (strictSymmetricThresholdRecordEdge source.records threshold) u v :=by
  constructor
  · intro hlt
    cases hca : source.forest.lca
        (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val u)
        (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val v) with
    | none =>simp only [forestBottleneckValue,hca,not_top_lt] at hlt
    | some C =>
      have hCT : source.merges.height C<threshold :=by
        simpa only [forestBottleneckValue,hca,WithTop.coe_lt_coe] using hlt
      have hp:= (source.threshold hn u v (source.merges.height C) (source.height_nonnegative hn C)).mp
        (show forestBottleneckValue source.forest source.merges.height
          (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val) u v≤(source.merges.height C : WithTop ℝ) by
            simp only [forestBottleneckValue,hca,le_refl])
      exact Relation.ReflTransGen.lift' id (fun a b h=>by
        obtain ⟨weight,he,hweight⟩:=h
        exact Relation.ReflTransGen.single ⟨weight,he,hweight.trans_lt hCT⟩) _ _ hp
  · intro hp
    obtain ⟨W,hW,hWT,hpath⟩:=strictRecordPath_bounded source.records threshold hpos u v hp
    have hle:=(source.threshold hn u v W hW).mpr hpath
    exact hle.trans_lt (WithTop.coe_lt_coe.mpr hWT)

end SSSP.Local
