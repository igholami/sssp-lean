import SSSP.Outer.OuterGridSupports

/-! Lowered support starts depend on the set of offered scales, independently
of block numbering, order, duplicate offers or unused empty block slots. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model
open scoped Classical

private theorem foldNameMinimum_present (xs : List ℝ) (initial : Option ℝ)
    (x : ℝ) (hx : x∈xs) : (xs.foldl (fun acc s =>insertNameMinimum s acc) initial).isSome=true := by
  cases xs with
  | nil => cases hx
  | cons y rest =>
      apply (foldl_insertNameMinimum_spec rest (insertNameMinimum y initial)).1
      cases initial <;> rfl

 theorem foldNameMinimum_mem_ext (xs ys : List ℝ) (initial : Option ℝ)
    (members : ∀x,x∈xs ↔ x∈ys) :
    xs.foldl (fun acc s =>insertNameMinimum s acc) initial=
      ys.foldl (fun acc s =>insertNameMinimum s acc) initial := by
  have leftPresent : ∀v,ys.foldl (fun acc s =>insertNameMinimum s acc) initial=some v →
      (xs.foldl (fun acc s =>insertNameMinimum s acc) initial).isSome=true := by
    intro v hv
    rcases (foldl_insertNameMinimum_spec ys initial).2 v hv |>.1 with origin | offered
    · exact (foldl_insertNameMinimum_spec xs initial).1 (by rw [origin];rfl)
    · exact foldNameMinimum_present xs initial v ((members v).mpr offered)
  have rightPresent : ∀v,xs.foldl (fun acc s =>insertNameMinimum s acc) initial=some v →
      (ys.foldl (fun acc s =>insertNameMinimum s acc) initial).isSome=true := by
    intro v hv
    rcases (foldl_insertNameMinimum_spec xs initial).2 v hv |>.1 with origin | offered
    · exact (foldl_insertNameMinimum_spec ys initial).1 (by rw [origin];rfl)
    · exact foldNameMinimum_present ys initial v ((members v).mp offered)
  cases hx : xs.foldl (fun acc s =>insertNameMinimum s acc) initial with
  | none =>
      cases hy : ys.foldl (fun acc s =>insertNameMinimum s acc) initial with
      | none => rfl
      | some b => have hh := leftPresent b hy;rw [hx] at hh;cases hh
  | some a =>
      cases hy : ys.foldl (fun acc s =>insertNameMinimum s acc) initial with
      | none => have hh := rightPresent a hx;rw [hy] at hh;cases hh
      | some b =>
          apply congrArg some
          have hxs := (foldl_insertNameMinimum_spec xs initial).2 a hx
          have hys := (foldl_insertNameMinimum_spec ys initial).2 b hy
          apply le_antisymm
          · rcases hys.1 with origin | offered
            · exact hxs.2.2 b origin
            · exact hxs.2.1 b ((members b).mpr offered)
          · rcases hxs.1 with origin | offered
            · exact hys.2.2 a origin
            · exact hys.2.1 a ((members a).mp offered)

 theorem lowerOuterSupports_catalogue_ext {nb₁ nb₂ k : ℕ}
    (aligned₁ : Fin nb₁→Bool) (entry₁ : Fin nb₁→Option (Fin k×ℝ)) (scale₁ : Fin nb₁→ℝ)
    (aligned₂ : Fin nb₂→Bool) (entry₂ : Fin nb₂→Option (Fin k×ℝ)) (scale₂ : Fin nb₂→ℝ)
    (names : Fin k→Option ℝ)
    (catalogue : ∀idx s,(∃B,outerAlignedName aligned₁ entry₁ B=some idx ∧ scale₁ B=s) ↔
      (∃B,outerAlignedName aligned₂ entry₂ B=some idx ∧ scale₂ B=s)) :
    (lowerOuterSupports aligned₁ entry₁ scale₁ (List.finRange nb₁) names).val=
      (lowerOuterSupports aligned₂ entry₂ scale₂ (List.finRange nb₂) names).val := by
  funext idx
  rw [lowerOuterSupports_val,lowerOuterSupports_val]
  apply foldNameMinimum_mem_ext
  intro s
  simpa only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] using catalogue idx s
end SSSP.Outer
