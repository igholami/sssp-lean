import SSSP.Primitives.KruskalMergeLeaves
import SSSP.Primitives.KruskalMergeInvariant

/-! Sorted merge weights make the actual returned height array monotone toward
parents. Allocation certificates concern indices only and execute no oracle. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def MergeHeightsMonotone {n k : ℕ} (s : KruskalMergeState n k) : Prop :=
  ∀u p,s.parent u=some p→s.height u≤s.height p

 theorem kruskalMergeStep_heights_monotone {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hm : MergeHeightsMonotone s) (hz : s.parent fresh=none)
    (hb : ∀u,s.height u≤weight) :
    MergeHeightsMonotone (kruskalMergeStep s x y fresh weight).val := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs with he
  · exact hm
  · intro u p hp
    dsimp only at hp ⊢
    by_cases hpf : p=fresh
    · subst p
      rw [Function.update_self]
      by_cases huf : u=fresh
      · subst u;rw [Function.update_self]
      · rw [Function.update_of_ne huf];exact hb u
    · rw [Function.update_of_ne hpf]
      have hright : u≠s.componentNode (findMergeRepresentatives s.components x y).val.right := by
        intro hr;subst u
        simp only [Function.update_self,Option.some.injEq] at hp
        exact hpf hp.symm
      rw [Function.update_of_ne hright] at hp
      have hleft : u≠s.componentNode (findMergeRepresentatives s.components x y).val.left := by
        intro hl;subst u
        simp only [Function.update_self,Option.some.injEq] at hp
        exact hpf hp.symm
      rw [Function.update_of_ne hleft] at hp
      have huf : u≠fresh := by intro hf;subst u;rw [hz] at hp;cases hp
      rw [Function.update_of_ne huf]
      exact hm u p hp

 theorem kruskalMergeLoop_heights_monotone {n k : ℕ}
    (events : List (KruskalMergeEvent n k)) (s : KruskalMergeState n k)
    (hm : MergeHeightsMonotone s) (hp : MergeParentsIncreasing s)
    (horder : events.Pairwise fun a b=>a.node.val<b.node.val)
    (hweights : events.Pairwise fun a b=>a.weight≤b.weight)
    (hb : ∀e∈events,KruskalAllocatedBelow s e.node.val)
    (hw : ∀e∈events,∀u,s.height u≤e.weight) :
    MergeHeightsMonotone (kruskalMergeLoop events s).val := by
  induction events generalizing s with
  | nil=>exact hm
  | cons e events ih=>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp horder
    obtain ⟨hwhead,hwtail⟩ := List.pairwise_cons.mp hweights
    have hbound := hb e List.mem_cons_self
    have hz : s.parent e.node=none := by
      cases he : s.parent e.node with
      | none=>rfl
      | some p=>
        have h1 := hp e.node p he
        have h2 := hbound.2 e.node p he
        omega
    have hm' := kruskalMergeStep_heights_monotone s e.src e.dst e.node e.weight hm hz
      (hw e List.mem_cons_self)
    obtain ⟨hp',hnodes⟩ := kruskalMergeStep_parents s e.src e.dst e.node e.weight hp hbound.1
    have hparents := kruskalMergeStep_parent_bound s e.src e.dst e.node e.weight hbound.2
    apply ih (kruskalMergeStep s e.src e.dst e.node e.weight).val hm' hp' htail hwtail
    · intro f hf
      exact ⟨fun r=>lt_of_le_of_lt (hnodes r) (hhead f hf),
        fun u v huv=>lt_of_le_of_lt (hparents u v huv) (hhead f hf)⟩
    · intro f hf u
      rcases kruskalMergeStep_height_origin s e.src e.dst e.node e.weight u with he|he
      · rw [he];exact hw f (List.mem_cons_of_mem e hf) u
      · rw [he];exact hwhead f hf

 theorem buildKruskalMerges_heights_monotone {n k : ℕ} (leaf : Fin n→Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b=>a.node.val<b.node.val)
    (hweights : events.Pairwise fun a b=>a.weight≤b.weight)
    (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
    (hw : ∀e∈events,0≤e.weight) :
    MergeHeightsMonotone (buildKruskalMerges leaf events).val := by
  apply kruskalMergeLoop_heights_monotone events (kruskalMergeInit leaf).val
  · intro u p hp;change none=some p at hp;cases hp
  · intro u p hp;change none=some p at hp;cases hp
  · exact horder
  · exact hweights
  · intro e he
    exact ⟨hf e he,fun u p hp=>by change none=some p at hp;cases hp⟩
  · intro e he u
    exact hw e he

end SSSP.Primitives
