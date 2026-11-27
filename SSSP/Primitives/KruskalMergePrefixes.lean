import SSSP.Primitives.KruskalMergeConnectivity
import SSSP.Primitives.KruskalThresholdStep

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem kruskalMergeLoop_append_val {n k : ℕ}
    (front back : List (KruskalMergeEvent n k)) (s : KruskalMergeState n k) :
    (kruskalMergeLoop (front ++ back) s).val =
      (kruskalMergeLoop back (kruskalMergeLoop front s).val).val := by
  induction front generalizing s with
  | nil => rfl
  | cons e front ih =>
    simpa only [List.cons_append,kruskalMergeLoop,Comp.bind_val'] using
      ih (kruskalMergeStep s e.src e.dst e.node e.weight).val

theorem buildKruskalMerges_append_one {n k : ℕ} (leaf : Fin n → Fin k)
    (front : List (KruskalMergeEvent n k)) (e : KruskalMergeEvent n k) :
    (buildKruskalMerges leaf (front ++ [e])).val =
      (kruskalMergeStep (buildKruskalMerges leaf front).val e.src e.dst e.node e.weight).val := by
  change (kruskalMergeLoop (front ++ [e]) (kruskalMergeInit leaf).val).val = _
  rw [kruskalMergeLoop_append_val]
  rfl

theorem kruskalMergeStep_allocated {n k : ℕ} (s : KruskalMergeState n k)
    (bound : ℕ) (hb : KruskalAllocatedBelow s bound)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) (hf : fresh.val < bound) :
    KruskalAllocatedBelow (kruskalMergeStep s x y fresh weight).val bound := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs with he
  · exact hb
  · constructor
    · intro r
      change ((Function.update s.componentNode
        (findMergeRepresentatives s.components x y).val.joined fresh) r).val < bound
      by_cases hr : r = (findMergeRepresentatives s.components x y).val.joined
      · subst r; simpa only [Function.update_self] using hf
      · rw [Function.update_of_ne hr]; exact hb.1 r
    · intro u v huv
      dsimp only at huv
      by_cases hr : u = s.componentNode (findMergeRepresentatives s.components x y).val.right
      · subst u
        simp only [Function.update_self] at huv
        cases huv
        exact hf
      · rw [Function.update_of_ne hr] at huv
        by_cases hl : u = s.componentNode (findMergeRepresentatives s.components x y).val.left
        · subst u
          simp only [Function.update_self] at huv
          cases huv
          exact hf
        · rw [Function.update_of_ne hl] at huv
          exact hb.2 u v huv

theorem kruskalMergeLoop_allocated {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (s : KruskalMergeState n k) (bound : ℕ) (hb : KruskalAllocatedBelow s bound)
    (hf : ∀ e ∈ events, e.node.val < bound) :
    KruskalAllocatedBelow (kruskalMergeLoop events s).val bound := by
  induction events generalizing s with
  | nil => exact hb
  | cons e events ih =>
    exact ih (kruskalMergeStep s e.src e.dst e.node e.weight).val
      (kruskalMergeStep_allocated s bound hb e.src e.dst e.node e.weight (hf e List.mem_cons_self))
      (fun f hfm => hf f (List.mem_cons_of_mem e hfm))

theorem buildKruskalMerges_allocated {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (bound : ℕ)
    (hl : ∀ r, (leaf r).val < bound) (hf : ∀ e ∈ events, e.node.val < bound) :
    KruskalAllocatedBelow (buildKruskalMerges leaf events).val bound := by
  apply kruskalMergeLoop_allocated events (kruskalMergeInit leaf).val bound _ hf
  constructor
  · exact hl
  · intro u v huv
    change none = some v at huv
    cases huv

end SSSP.Primitives
