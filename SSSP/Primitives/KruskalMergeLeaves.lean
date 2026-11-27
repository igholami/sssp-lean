import SSSP.Primitives.KruskalMergeConstruction

/-! Parent targets and height labels come only from the actual merge events. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem kruskalMergeStep_noIncoming {n k : ℕ} (state : KruskalMergeState n k)
    (x y : Fin n) (fresh target : Fin k) (weight : ℝ) (hne : fresh≠target)
    (hi : ∀ u,state.parent u≠some target) :
    ∀ u,(kruskalMergeStep state x y fresh weight).val.parent u≠some target := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs
  · exact hi
  · intro u hu
    simp only [Function.update_apply] at hu
    split_ifs at hu <;> first | exact hne (Option.some.inj hu) | exact hi u hu

theorem kruskalMergeLoop_noIncoming {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (state : KruskalMergeState n k) (target : Fin k)
    (he : ∀ e∈events,e.node≠target) (hi : ∀ u,state.parent u≠some target) :
    ∀ u,(kruskalMergeLoop events state).val.parent u≠some target := by
  induction events generalizing state with
  | nil => exact hi
  | cons e rest ih =>
    simp only [kruskalMergeLoop,Comp.bind_val']
    exact ih (kruskalMergeStep state e.src e.dst e.node e.weight).val
      (fun f hf => he f (List.mem_cons_of_mem e hf))
      (kruskalMergeStep_noIncoming state e.src e.dst e.node target e.weight
        (he e (List.mem_cons_self ..)) hi)

theorem buildKruskalMerges_leaf_noIncoming {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (hf : ∀ e∈events,∀ r,(leaf r).val<e.node.val) (r : Fin n) :
    ∀ u,(buildKruskalMerges leaf events).val.parent u≠some (leaf r) := by
  apply kruskalMergeLoop_noIncoming events (kruskalMergeInit leaf).val (leaf r)
  · intro e he hsame
    have hh := hf e he r
    rw [hsame] at hh
    omega
  · intro u h
    change none=some (leaf r) at h
    cases h

theorem kruskalMergeStep_height_origin {n k : ℕ} (state : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) (u : Fin k) :
    (kruskalMergeStep state x y fresh weight).val.height u=state.height u ∨
      (kruskalMergeStep state x y fresh weight).val.height u=weight := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · by_cases he : u=fresh
    · exact Or.inr (by simp [he])
    · exact Or.inl (by simp [he])

theorem kruskalMergeLoop_height_origin {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (state : KruskalMergeState n k) (u : Fin k) :
    (kruskalMergeLoop events state).val.height u=state.height u ∨
      ∃ e∈events,(kruskalMergeLoop events state).val.height u=e.weight := by
  induction events generalizing state with
  | nil => exact Or.inl rfl
  | cons e rest ih =>
    simp only [kruskalMergeLoop,Comp.bind_val']
    rcases ih (kruskalMergeStep state e.src e.dst e.node e.weight).val with h | ⟨f,hf,h⟩
    · rcases kruskalMergeStep_height_origin state e.src e.dst e.node e.weight u with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨e,List.mem_cons_self ..,h.trans h'⟩
    · exact Or.inr ⟨f,List.mem_cons_of_mem e hf,h⟩

theorem buildKruskalMerges_height_origin {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (u : Fin k) :
    (buildKruskalMerges leaf events).val.height u=0 ∨
      ∃ e∈events,(buildKruskalMerges leaf events).val.height u=e.weight :=
  kruskalMergeLoop_height_origin events (kruskalMergeInit leaf).val u

end SSSP.Primitives
