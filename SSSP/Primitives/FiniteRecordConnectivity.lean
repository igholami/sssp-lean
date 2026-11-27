import SSSP.Primitives.KruskalEnumeratedGroups

/-! Every finite record path uses some positive finite strict threshold.
The existential bound is erased proof data and does not alter any execution. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem weightedRecordUnion_mem {n : ℕ} (records : List (WeightedMergeRecord n)) (u v : Fin n) :
    UFOp.union u v∈records.map (fun r => UFOp.union r.1 r.2.1) ↔ ∃w,(u,v,w)∈records := by
  constructor
  · intro h
    obtain ⟨r,hr,hEq⟩ := List.mem_map.mp h
    obtain ⟨hs,ht⟩ := UFOp.union.inj hEq
    refine ⟨r.2.2,?_⟩
    change (r.1,r.2.1,r.2.2)∈records at hr
    simpa only [hs,ht] using hr
  · rintro ⟨w,hw⟩
    exact List.mem_map.mpr ⟨(u,v,w),hw,rfl⟩

 theorem strictWeightedRecord_mono {n : ℕ} (records : List (WeightedMergeRecord n))
    {a b : ℝ} (hab : a≤b) {u v : Fin n} :
    Relation.EqvGen (strictWeightedRecordEdge records a) u v →
      Relation.EqvGen (strictWeightedRecordEdge records b) u v := by
  apply Relation.EqvGen.mono
  intro x y h
  obtain ⟨w,hm,hw⟩ := h
  exact ⟨w,hm,hw.trans_le hab⟩

 theorem recordUnion_exists_strict_threshold {n : ℕ} (records : List (WeightedMergeRecord n))
    (u v : Fin n) :
    ufEquiv (records.map (fun r => UFOp.union r.1 r.2.1)) u v ↔
      ∃W : ℝ,0<W ∧ Relation.EqvGen (strictWeightedRecordEdge records W) u v := by
  have hedge : (fun a b => UFOp.union a b∈records.map (fun r => UFOp.union r.1 r.2.1))=
      (fun a b => ∃w,(a,b,w)∈records) := by
    funext a b
    exact propext (weightedRecordUnion_mem records a b)
  unfold ufEquiv
  rw [hedge]
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨w,hw⟩ := hab
      have hpos : 0<max 0 w+1 := by have h:=le_max_left (0:ℝ) w;linarith
      have hlt : w<max 0 w+1 := by have h:=le_max_right (0:ℝ) w;linarith
      exact ⟨max 0 w+1,hpos,Relation.EqvGen.rel a b ⟨w,hw,hlt⟩⟩
    | refl a => exact ⟨1,by norm_num,Relation.EqvGen.refl a⟩
    | symm a b hab ih =>
      obtain ⟨W,hW,hpath⟩ := ih
      exact ⟨W,hW,Relation.EqvGen.symm a b hpath⟩
    | trans a b c hab hbc ih₁ ih₂ =>
      obtain ⟨x,hx,hpath₁⟩ := ih₁
      obtain ⟨y,hy,hpath₂⟩ := ih₂
      exact ⟨max x y,hx.trans_le (le_max_left _ _),Relation.EqvGen.trans a b c
        (strictWeightedRecord_mono records (le_max_left _ _) hpath₁)
        (strictWeightedRecord_mono records (le_max_right _ _) hpath₂)⟩
  · rintro ⟨W,hW,hpath⟩
    apply Relation.EqvGen.mono ?_ u v hpath
    intro a b h
    obtain ⟨w,hw,_⟩ := h
    exact ⟨w,hw⟩

end SSSP.Primitives
