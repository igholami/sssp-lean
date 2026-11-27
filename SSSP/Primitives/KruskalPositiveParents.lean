import SSSP.Primitives.KruskalMergeConstruction

/-! A positive merge event assigns positive height to every new parent. Unused
zero-height allocation slots never become parent targets. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def MergeParentHeightsPositive {n k : ℕ} (state : KruskalMergeState n k) : Prop :=
  ∀u p,state.parent u=some p → 0<state.height p

theorem kruskalMergeStep_parent_height_pos {n k : ℕ} (state : KruskalMergeState n k)
    (hs : MergeParentHeightsPositive state) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hw : 0<weight) : MergeParentHeightsPositive (kruskalMergeStep state x y fresh weight).val := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs with same
  · exact hs
  · intro u p hp
    dsimp only at hp ⊢
    have hc : p=fresh ∨ state.parent u=some p := by
      by_cases hr : u=state.componentNode (findMergeRepresentatives state.components x y).val.right
      · subst u
        simp only [Function.update_self,Option.some.injEq] at hp
        exact Or.inl hp.symm
      · rw [Function.update_of_ne hr] at hp
        by_cases hl : u=state.componentNode (findMergeRepresentatives state.components x y).val.left
        · subst u
          simp only [Function.update_self,Option.some.injEq] at hp
          exact Or.inl hp.symm
        · rw [Function.update_of_ne hl] at hp
          exact Or.inr hp
    rcases hc with rfl | hp
    · simpa only [Function.update_self] using hw
    · by_cases he : p=fresh
      · subst p
        simpa only [Function.update_self] using hw
      · simpa only [Function.update_of_ne he] using hs u p hp

theorem kruskalMergeLoop_parent_height_pos {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (state : KruskalMergeState n k) (hs : MergeParentHeightsPositive state)
    (hw : ∀e∈events,0<e.weight) :
    MergeParentHeightsPositive (kruskalMergeLoop events state).val := by
  induction events generalizing state with
  | nil => exact hs
  | cons e rest ih =>
    exact ih (kruskalMergeStep state e.src e.dst e.node e.weight).val
      (kruskalMergeStep_parent_height_pos state hs e.src e.dst e.node e.weight (hw e (List.mem_cons_self ..)))
      (fun f hf => hw f (List.mem_cons_of_mem _ hf))

theorem buildKruskalMerges_parent_height_pos {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (hw : ∀e∈events,0<e.weight) :
    MergeParentHeightsPositive (buildKruskalMerges leaf events).val := by
  apply kruskalMergeLoop_parent_height_pos events (kruskalMergeInit leaf).val _ hw
  intro u p hp
  cases hp

end SSSP.Primitives
