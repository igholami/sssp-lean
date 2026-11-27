import SSSP.Primitives.KruskalMergeLeaves

/-! Each nonzero stored merge height retains its actual allocating event node.
This permits constant-time class lookup by the enumerated event position. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem kruskalMergeStep_height_origin_node {n k : ℕ} (state : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) (u : Fin k) :
    (kruskalMergeStep state x y fresh weight).val.height u=state.height u ∨
      (u=fresh ∧(kruskalMergeStep state x y fresh weight).val.height u=weight) :=by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · by_cases he : u=fresh
    · exact Or.inr ⟨he,by simp [he]⟩
    · exact Or.inl (by simp [he])

theorem kruskalMergeLoop_height_origin_node {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (state : KruskalMergeState n k) (u : Fin k) :
    (kruskalMergeLoop events state).val.height u=state.height u ∨
      ∃e∈events,e.node=u ∧(kruskalMergeLoop events state).val.height u=e.weight :=by
  induction events generalizing state with
  | nil =>exact Or.inl rfl
  | cons e rest ih =>
    simp only [kruskalMergeLoop,Comp.bind_val']
    rcases ih (kruskalMergeStep state e.src e.dst e.node e.weight).val with h|⟨f,hf,hnode,hheight⟩
    · rcases kruskalMergeStep_height_origin_node state e.src e.dst e.node e.weight u with hold|⟨hnode,hnew⟩
      · exact Or.inl (h.trans hold)
      · exact Or.inr ⟨e,List.mem_cons_self,hnode.symm,h.trans hnew⟩
    · exact Or.inr ⟨f,List.mem_cons_of_mem _ hf,hnode,hheight⟩

theorem buildKruskalMerges_height_origin_node {n k : ℕ} (leaf : Fin n→Fin k)
    (events : List (KruskalMergeEvent n k)) (u : Fin k) :
    (buildKruskalMerges leaf events).val.height u=0 ∨
      ∃e∈events,e.node=u ∧(buildKruskalMerges leaf events).val.height u=e.weight :=
  kruskalMergeLoop_height_origin_node events (kruskalMergeInit leaf).val u

end SSSP.Primitives
