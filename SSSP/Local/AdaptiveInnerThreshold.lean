import SSSP.Local.GridDefinitions

/-! One downward original-weight predicate describes every rounded inner
threshold. The absent-grid case is exact comparison sorting. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

noncomputable def adaptiveInnerThreshold (cutoff : ℝ) (grid : Option DoublingGrid)
 (W w : ℝ) : Prop := w<cutoff ∨match grid with
 | none =>w≤W
 | some grid =>∃i : Fin grid.len,grid.base i≤W ∧w<2*grid.base i

theorem adaptiveInnerThreshold_down (cutoff : ℝ) (grid : Option DoublingGrid) (W : ℝ)
 {x y : ℝ} (hxy : x≤y) (hy : adaptiveInnerThreshold cutoff grid W y) :
 adaptiveInnerThreshold cutoff grid W x := by
 rcases hy with hy|hy
 · exact Or.inl (hxy.trans_lt hy)
 · apply Or.inr
   cases grid with
   | none =>exact hxy.trans hy
   | some grid =>obtain ⟨i,hi,hw⟩:=hy;exact ⟨i,hi,hxy.trans_lt hw⟩

theorem adaptiveInnerThreshold_exact (cutoff W w : ℝ) (above : cutoff≤w) :
 adaptiveInnerThreshold cutoff none W w ↔w≤W := by
 constructor
 · rintro (h|h)
   · exact False.elim (not_lt_of_ge above h)
   · exact h
 · exact Or.inr

theorem adaptiveInnerThreshold_grid (cutoff W w : ℝ) (grid : DoublingGrid)
 (i : Fin grid.len) (above : cutoff≤w) (lower : grid.base i≤w) (upper : w<2*grid.base i) :
 adaptiveInnerThreshold cutoff (some grid) W w ↔grid.base i≤W := by
 constructor
 · rintro (h|⟨j,hj,hw⟩)
   · exact False.elim (not_lt_of_ge above h)
   · by_cases hij : i.val≤j.val
     · by_cases he : i=j
       · simpa only [he] using hj
       · have hi : i.val<j.val := by have hn : i.val≠j.val:=fun h=>he (Fin.ext h);omega
         have hgap := grid.base_strictMono hi
         have hp := grid.base_pos i
         exact (by linarith only [hgap,hp] : grid.base i≤grid.base j).trans hj
     · have hgap := grid.base_strictMono (Nat.lt_of_not_ge hij)
       exact False.elim (not_lt_of_ge (hgap.trans lower) hw)
 · intro hi
   exact Or.inr ⟨i,hi,upper⟩
end SSSP.Local
