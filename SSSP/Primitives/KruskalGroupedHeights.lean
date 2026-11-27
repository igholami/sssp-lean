import SSSP.Primitives.KruskalGroupedConnectivity
import SSSP.Primitives.KruskalHeightMonotonicity
import SSSP.Primitives.KruskalNodeHeights

/-! Heights of independent component streams need only be ordered within each
component group. Node-group labels are erased provenance for the actual event
nodes; they execute no computation and introduce no operation-count premise. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem buildKruskalMerges_root_group {n k : ℕ} {β : Type} (group : Fin n → β)
    (leaf : Fin n → Fin k) (events : List (KruskalMergeEvent n k))
    (stable : ∀e∈events,group e.src=group e.dst) (u : Fin n) :
    group (rootOf (buildKruskalMerges leaf events).val.components u)=group u := by
  have hn : 1≤n := by have hu:=u.isLt;omega
  have hi := buildKruskalMerges_inv leaf events hn
  apply kruskalUnionOps_group group events stable
  apply (buildKruskalMerges_connected leaf events _ u).mp
  exact rootOf_of_isRoot hi (rootOf_isRoot hi u)

 theorem buildKruskalMerges_node_groups {n k : ℕ} {β : Type} (group : Fin n → β)
    (nodeGroup : Fin k → Option β) (leaf : Fin n → Fin k)
    (hleaf : ∀u,nodeGroup (leaf u)=some (group u))
    (events : List (KruskalMergeEvent n k))
    (stable : ∀e∈events,group e.src=group e.dst)
    (freshGroup : ∀e∈events,nodeGroup e.node=some (group e.src)) :
    ∀u,nodeGroup ((buildKruskalMerges leaf events).val.componentNode u)=some (group u) := by
  induction events using List.reverseRecOn with
  | nil => exact hleaf
  | append_singleton front e ih =>
    have hs : ∀f∈front,group f.src=group f.dst := fun f hf => stable f (List.mem_append_left _ hf)
    have hf : ∀f∈front,nodeGroup f.node=some (group f.src) := fun f hf => freshGroup f (List.mem_append_left _ hf)
    have hsrc := buildKruskalMerges_root_group group leaf front hs e.src
    have hdst := buildKruskalMerges_root_group group leaf front hs e.dst
    have hsd := stable e (List.mem_append_right _ (List.mem_singleton_self e))
    have hnew := freshGroup e (List.mem_append_right _ (List.mem_singleton_self e))
    let s := (buildKruskalMerges leaf front).val
    have hn : 1≤n := by have hu:=e.src.isLt;omega
    have hwin : group (findMergeRepresentatives s.components e.src e.dst).val.joined=group e.src := by
      rcases findMergeRepresentatives_joined_mem s.components (buildKruskalMerges_inv leaf front hn) e.src e.dst with h|h
      · rw [h];exact hsrc
      · rw [h];exact hdst.trans hsd.symm
    rw [buildKruskalMerges_append_one,kruskalMergeStep_val]
    dsimp only
    split_ifs
    · exact ih hs hf
    · intro u
      change nodeGroup ((Function.update s.componentNode
        (findMergeRepresentatives s.components e.src e.dst).val.joined e.node) u)=some (group u)
      by_cases hu : u=(findMergeRepresentatives s.components e.src e.dst).val.joined
      · subst u
        rw [Function.update_self]
        exact hnew.trans (congrArg some hwin.symm)
      · rw [Function.update_of_ne hu]
        exact ih hs hf u

 theorem kruskalMergeStep_heights_monotone_local {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hm : MergeHeightsMonotone s) (hz : s.parent fresh=none)
    (hincoming : ∀u,s.parent u≠some fresh)
    (hb : ∀u,u=s.componentNode (findMergeRepresentatives s.components x y).val.left ∨
      u=s.componentNode (findMergeRepresentatives s.components x y).val.right → s.height u≤weight) :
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
      · rw [Function.update_of_ne huf]
        apply hb u
        by_cases hr : u=s.componentNode (findMergeRepresentatives s.components x y).val.right
        · exact Or.inr hr
        · rw [Function.update_of_ne hr] at hp
          by_cases hl : u=s.componentNode (findMergeRepresentatives s.components x y).val.left
          · exact Or.inl hl
          · rw [Function.update_of_ne hl] at hp
            exact False.elim (hincoming u hp)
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

 theorem buildKruskalMerges_grouped_heights_monotone {n k : ℕ} {β : Type} (group : Fin n → β)
    (nodeGroup : Fin k → Option β) (leaf : Fin n → Fin k)
    (hleaf : ∀u,nodeGroup (leaf u)=some (group u))
    (events : List (KruskalMergeEvent n k)) :
    ∀(horder : events.Pairwise fun a b=>a.node.val<b.node.val)
      (hweights : events.Pairwise fun a b=>group a.src=group b.src → a.weight≤b.weight)
      (stable : ∀e∈events,group e.src=group e.dst)
      (freshGroup : ∀e∈events,nodeGroup e.node=some (group e.src))
      (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
      (hw : ∀e∈events,0≤e.weight),
    MergeHeightsMonotone (buildKruskalMerges leaf events).val := by
  induction events using List.reverseRecOn with
  | nil => intro _ _ _ _ _ _ u p hp;change none=some p at hp;cases hp
  | append_singleton front e ih =>
    intro horder hweights stable freshGroup hf hw
    obtain ⟨hord,_,hcross⟩ := List.pairwise_append.mp horder
    obtain ⟨hwt,_,hwcross⟩ := List.pairwise_append.mp hweights
    have hs : ∀f∈front,group f.src=group f.dst := fun f hm => stable f (List.mem_append_left _ hm)
    have hg : ∀f∈front,nodeGroup f.node=some (group f.src) := fun f hm => freshGroup f (List.mem_append_left _ hm)
    have hfl : ∀f∈front,∀r,(leaf r).val<f.node.val := fun f hm => hf f (List.mem_append_left _ hm)
    have hwl : ∀f∈front,0≤f.weight := fun f hm => hw f (List.mem_append_left _ hm)
    have hne : 0≤e.weight := hw e (List.mem_append_right _ (List.mem_singleton_self e))
    let s := (buildKruskalMerges leaf front).val
    have hn : 1≤n := by have hu:=e.src.isLt;omega
    have hp := buildKruskalMerges_parents leaf front hord hfl
    have hb := buildKruskalMerges_allocated leaf front e.node.val
      (hf e (List.mem_append_right _ (List.mem_singleton_self e)))
      (fun f hm => hcross f hm e (List.mem_singleton_self e))
    have hz : s.parent e.node=none := by
      cases hz : s.parent e.node with
      | none => rfl
      | some p => have h1 := hp e.node p hz;have h2 := hb.2 e.node p hz;omega
    have hincoming : ∀u,s.parent u≠some e.node := by
      intro u hu
      have hh := hb.2 u e.node hu
      omega
    have hnode := buildKruskalMerges_node_groups group nodeGroup leaf hleaf front hs hg
    have hroots := buildKruskalMerges_root_group group leaf front hs
    have ho := findMergeRepresentatives_components s.components (buildKruskalMerges_inv leaf front hn) e.src e.dst
    have hsource : nodeGroup (s.componentNode (findMergeRepresentatives s.components e.src e.dst).val.left)=some (group e.src) := by
      rw [hnode,ho.1,hroots]
    have htarget : nodeGroup (s.componentNode (findMergeRepresentatives s.components e.src e.dst).val.right)=some (group e.src) := by
      rw [hnode,ho.2.1,hroots,stable e (List.mem_append_right _ (List.mem_singleton_self e))]
    have hbound : ∀u,nodeGroup u=some (group e.src) → s.height u≤e.weight := by
      intro u hu
      rcases buildKruskalMerges_height_origin_node leaf front u with hz|⟨f,hm,hfn,hh⟩
      · rw [hz];exact hne
      · rw [hh]
        have hsame : group f.src=group e.src := Option.some.inj ((hg f hm).symm.trans ((congrArg nodeGroup hfn).trans hu))
        exact hwcross f hm e (List.mem_singleton_self e) hsame
    rw [buildKruskalMerges_append_one]
    apply kruskalMergeStep_heights_monotone_local s e.src e.dst e.node e.weight
      (ih hord hwt hs hg hfl hwl) hz hincoming
    intro u hu
    rcases hu with rfl|rfl
    · exact hbound _ hsource
    · exact hbound _ htarget

end SSSP.Primitives
