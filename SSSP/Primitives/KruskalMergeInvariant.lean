import SSSP.Primitives.KruskalMergeConstruction
import SSSP.Primitives.ParentMergeLCA

set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

/-- The actual reconstruction root of each union-find component has exactly
its leaves below it. The invariant keeps the roots distinct and terminal. -/
structure KruskalComponentInv {n k : ℕ} (leaf : Fin n → Fin k)
    (s : KruskalMergeState n k) : Prop where
  valid : UFInv s.components
  terminal : ∀ x, s.parent (s.componentNode (rootOf s.components x)) = none
  distinct : ∀ x y,
    s.componentNode (rootOf s.components x) = s.componentNode (rootOf s.components y) ↔
      rootOf s.components x = rootOf s.components y
  reaches : ∀ x, ParentReach s.parent (leaf x) (s.componentNode (rootOf s.components x))

theorem kruskalMergeInit_componentInv {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) : KruskalComponentInv leaf (kruskalMergeInit leaf).val := by
  constructor
  · exact ufInit_inv n
  · intro x; rfl
  · intro x y
    change leaf (rootOf (ufInit n).val x) = leaf (rootOf (ufInit n).val y) ↔
      rootOf (ufInit n).val x = rootOf (ufInit n).val y
    simp only [ufInit_rootOf]
    exact hinj.eq_iff
  · intro x
    change ParentReach (fun _ : Fin k => none) (leaf x) (leaf (rootOf (ufInit n).val x))
    rw [ufInit_rootOf]
    exact .refl

theorem findMergeRepresentatives_root_cases {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y u : Fin n) :
    let out := (findMergeRepresentatives s x y).val
    rootOf out.state u = if rootOf s u = rootOf s x ∨ rootOf s u = rootOf s y
      then out.joined else rootOf s u := by
  dsimp only
  by_cases h : rootOf s u = rootOf s x ∨ rootOf s u = rootOf s y
  · rw [if_pos h]
    have hc := (findMergeRepresentatives_components s hs x y).2.2 u x
    have hu : rootOf (findMergeRepresentatives s x y).val.state u =
        rootOf (findMergeRepresentatives s x y).val.state x := by
      apply hc.mpr
      rcases h with hx | hy
      · exact Or.inl hx
      · exact Or.inr (Or.inr ⟨hy,rfl⟩)
    exact hu.trans (findMergeRepresentatives_joined s hs x y).symm
  · rw [if_neg h]
    exact findMergeRepresentatives_outside s hs x y u
      (fun hh => h (Or.inl hh)) (fun hh => h (Or.inr hh))

theorem findMergeRepresentatives_outside_ne_joined {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y u : Fin n)
    (hux : rootOf s u ≠ rootOf s x) (huy : rootOf s u ≠ rootOf s y) :
    rootOf s u ≠ (findMergeRepresentatives s x y).val.joined := by
  intro he
  have hu := findMergeRepresentatives_outside s hs x y u hux huy
  have hx := findMergeRepresentatives_joined s hs x y
  have hsame : rootOf (findMergeRepresentatives s x y).val.state u =
      rootOf (findMergeRepresentatives s x y).val.state x := hu.trans (he.trans hx)
  rcases ((findMergeRepresentatives_components s hs x y).2.2 u x).mp hsame with h | h | h
  · exact hux h
  · exact hux h.1
  · exact huy h.1

theorem KruskalComponentInv.rooted_root {n k : ℕ} {leaf : Fin n → Fin k}
    {s : KruskalMergeState n k} (h : KruskalComponentInv leaf s)
    (F : RootedForest k) (hp : F.parent = s.parent) (x : Fin n) :
    F.rootOf (leaf x) = s.componentNode (rootOf s.components x) := by
  have hreach : ParentReach F.parent (leaf x) (s.componentNode (rootOf s.components x)) := by
    rw [hp]
    exact h.reaches x
  have ha := (F.parentReach_iff _ _).mp hreach
  have ht : F.parent (s.componentNode (rootOf s.components x)) = none := by
    rw [hp]
    exact h.terminal x
  exact (F.rootOf_eq_of_isAncestor ha).trans (F.rootOf_root _ ht)

theorem KruskalComponentInv.rooted_components {n k : ℕ} {leaf : Fin n → Fin k}
    {s : KruskalMergeState n k} (h : KruskalComponentInv leaf s)
    (F : RootedForest k) (hp : F.parent = s.parent) (x y : Fin n) :
    F.sameComponent (leaf x) (leaf y) ↔ rootOf s.components x = rootOf s.components y := by
  change F.rootOf (leaf x) = F.rootOf (leaf y) ↔ _
  rw [h.rooted_root F hp x,h.rooted_root F hp y]
  exact h.distinct x y

theorem findMergeRepresentatives_same {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y : Fin n) (hxy : rootOf s x = rootOf s y) (u : Fin n) :
    rootOf (findMergeRepresentatives s x y).val.state u = rootOf s u := by
  have hm := findMergeRepresentatives_joined_mem s hs x y
  have hj : (findMergeRepresentatives s x y).val.joined = rootOf s x :=
    hm.elim id (fun h => h.trans hxy.symm)
  rw [findMergeRepresentatives_root_cases s hs x y u]
  split_ifs with hu
  · rcases hu with hx | hy
    · exact hj.trans hx.symm
    · exact hj.trans (hy.trans hxy.symm).symm
  · rfl

noncomputable def joinedKruskalState {n k : ℕ} (s : KruskalMergeState n k)
    (next : UFState n) (winner x y : Fin n) (fresh : Fin k) (weight : ℝ) :
    KruskalMergeState n k :=
  ⟨next,Function.update s.componentNode winner fresh,
    mergeParents s.parent (s.componentNode (rootOf s.components x))
      (s.componentNode (rootOf s.components y)) fresh,
    Function.update s.height fresh weight⟩

theorem joinedKruskalState_componentInv {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (next : UFState n) (hn : UFInv next) (winner x y : Fin n)
    (fresh : Fin k) (weight : ℝ)
    (hf : ∀ r, (s.componentNode r).val < fresh.val) (hz : s.parent fresh = none)
    (hroots : ∀ u, rootOf next u =
      if rootOf s.components u = rootOf s.components x ∨
          rootOf s.components u = rootOf s.components y then winner else rootOf s.components u)
    (houtside : ∀ u, ¬(rootOf s.components u = rootOf s.components x ∨
        rootOf s.components u = rootOf s.components y) → rootOf s.components u ≠ winner) :
    KruskalComponentInv leaf (joinedKruskalState s next winner x y fresh weight) := by
  let selected := fun u => rootOf s.components u = rootOf s.components x ∨
    rootOf s.components u = rootOf s.components y
  let left := s.componentNode (rootOf s.components x)
  let right := s.componentNode (rootOf s.components y)
  have hfin : ∀ r, fresh ≠ s.componentNode r := by
    intro r he
    have hv := congrArg Fin.val he
    have hh := hf r
    omega
  have hfl : fresh ≠ left := hfin _
  have hfr : fresh ≠ right := hfin _
  have hl : s.parent left = none := h.terminal x
  have hr : s.parent right = none := h.terminal y
  have hnodes : ∀ u, (Function.update s.componentNode winner fresh) (rootOf next u) =
      if selected u then fresh else s.componentNode (rootOf s.components u) := by
    intro u
    rw [hroots u]
    change (Function.update s.componentNode winner fresh)
      (if selected u then winner else rootOf s.components u) = _
    by_cases hu : selected u
    · rw [if_pos hu,if_pos hu,Function.update_self]
    · rw [if_neg hu,if_neg hu,Function.update_of_ne (houtside u hu)]
  constructor
  · exact hn
  · intro u
    change mergeParents s.parent left right fresh
      ((Function.update s.componentNode winner fresh) (rootOf next u)) = none
    rw [hnodes u]
    by_cases hu : selected u
    · rw [if_pos hu]
      simp [mergeParents,Function.update_apply,hfr,hfl,hz]
    · rw [if_neg hu]
      have hul : s.componentNode (rootOf s.components u) ≠ left := by
        intro he
        exact hu (Or.inl ((h.distinct u x).mp he))
      have hur : s.componentNode (rootOf s.components u) ≠ right := by
        intro he
        exact hu (Or.inr ((h.distinct u y).mp he))
      simpa [mergeParents,Function.update_apply,hur,hul] using h.terminal u
  · intro u v
    change (Function.update s.componentNode winner fresh) (rootOf next u) =
      (Function.update s.componentNode winner fresh) (rootOf next v) ↔ rootOf next u = rootOf next v
    rw [hnodes u,hnodes v,hroots u,hroots v]
    change (if selected u then fresh else s.componentNode (rootOf s.components u)) =
      (if selected v then fresh else s.componentNode (rootOf s.components v)) ↔
      (if selected u then winner else rootOf s.components u) =
      (if selected v then winner else rootOf s.components v)
    by_cases hu : selected u <;> by_cases hv : selected v
    · simp only [if_pos hu,if_pos hv]
    · simp only [if_pos hu,if_neg hv]
      exact iff_of_false (hfin _) (houtside v hv).symm
    · simp only [if_neg hu,if_pos hv]
      exact iff_of_false (hfin _).symm (houtside u hu)
    · simp only [if_neg hu,if_neg hv]
      exact h.distinct u v
  · intro u
    change ParentReach (mergeParents s.parent left right fresh) (leaf u)
      ((Function.update s.componentNode winner fresh) (rootOf next u))
    rw [hnodes u]
    by_cases hu : selected u
    · rw [if_pos hu]
      apply (mergeParents_reach_iff s.parent left right fresh hl hr hz hfl hfr (leaf u) fresh).mpr
      refine Or.inr ⟨?_,rfl⟩
      rcases hu with hux | huy
      · exact Or.inl (by simpa only [left,hux] using h.reaches u)
      · exact Or.inr (by simpa only [right,huy] using h.reaches u)
    · rw [if_neg hu]
      exact mergeParents_preserves s.parent left right fresh hl hr (h.reaches u)

/-- The actual traced merge step preserves the component/reconstruction
correspondence, including the path-compression-only branch. -/
theorem kruskalMergeStep_componentInv {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hf : ∀ r, (s.componentNode r).val < fresh.val) (hz : s.parent fresh = none) :
    KruskalComponentInv leaf (kruskalMergeStep s x y fresh weight).val := by
  let out := (findMergeRepresentatives s.components x y).val
  have ho := findMergeRepresentatives_components s.components h.valid x y
  have hn : UFInv out.state := findMergeRepresentatives_inv s.components h.valid x y
  rw [kruskalMergeStep_val]
  change KruskalComponentInv leaf
    (if out.left = out.right then {s with components := out.state}
      else ⟨out.state,Function.update s.componentNode out.joined fresh,
        Function.update (Function.update s.parent (s.componentNode out.left) (some fresh))
          (s.componentNode out.right) (some fresh),Function.update s.height fresh weight⟩)
  by_cases he : out.left = out.right
  · rw [if_pos he]
    have hxy : rootOf s.components x = rootOf s.components y :=
      ho.1.symm.trans (he.trans ho.2.1)
    have hi : ∀ u, rootOf out.state u = rootOf s.components u :=
      findMergeRepresentatives_same s.components h.valid x y hxy
    constructor
    · exact hn
    · intro u
      change s.parent (s.componentNode (rootOf out.state u)) = none
      rw [hi u]
      exact h.terminal u
    · intro u v
      change s.componentNode (rootOf out.state u) = s.componentNode (rootOf out.state v) ↔
        rootOf out.state u = rootOf out.state v
      rw [hi u,hi v]
      exact h.distinct u v
    · intro u
      change ParentReach s.parent (leaf u) (s.componentNode (rootOf out.state u))
      rw [hi u]
      exact h.reaches u
  · rw [if_neg he]
    have hj := joinedKruskalState_componentInv s h out.state hn out.joined x y fresh weight hf hz
      (findMergeRepresentatives_root_cases s.components h.valid x y)
      (fun u hu => findMergeRepresentatives_outside_ne_joined s.components h.valid x y u
        (fun hh => hu (Or.inl hh)) (fun hh => hu (Or.inr hh)))
    change KruskalComponentInv leaf
      ⟨out.state,Function.update s.componentNode out.joined fresh,
        Function.update (Function.update s.parent (s.componentNode out.left) (some fresh))
          (s.componentNode out.right) (some fresh),Function.update s.height fresh weight⟩
    rw [show out.left = rootOf s.components x from ho.1,
      show out.right = rootOf s.components y from ho.2.1]
    dsimp only [joinedKruskalState] at hj
    have hp : mergeParents s.parent (s.componentNode (rootOf s.components x))
        (s.componentNode (rootOf s.components y)) fresh =
        Function.update (Function.update s.parent (s.componentNode (rootOf s.components x)) (some fresh))
          (s.componentNode (rootOf s.components y)) (some fresh) := by
      funext z
      simp only [mergeParents,Function.update_apply]
      split_ifs <;> rfl
    rw [hp] at hj
    exact hj

@[simp] theorem kruskalMergeStep_components {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) :
    (kruskalMergeStep s x y fresh weight).val.components =
      (findMergeRepresentatives s.components x y).val.state := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs <;> rfl

def KruskalAllocatedBelow {n k : ℕ} (s : KruskalMergeState n k) (bound : ℕ) : Prop :=
  (∀ r, (s.componentNode r).val < bound) ∧
    ∀ u v, s.parent u = some v → v.val < bound

theorem kruskalMergeStep_parent_bound {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : ∀ u v, s.parent u = some v → v.val < fresh.val) :
    ∀ u v, (kruskalMergeStep s x y fresh weight).val.parent u = some v → v.val ≤ fresh.val := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs with he
  · intro u v huv
    exact (hb u v huv).le
  · intro u v huv
    dsimp only at huv
    by_cases hr : u = s.componentNode (findMergeRepresentatives s.components x y).val.right
    · subst u
      simp only [Function.update_self] at huv
      cases huv
      exact le_rfl
    · rw [Function.update_of_ne hr] at huv
      by_cases hl : u = s.componentNode (findMergeRepresentatives s.components x y).val.left
      · subst u
        simp only [Function.update_self] at huv
        cases huv
        exact le_rfl
      · rw [Function.update_of_ne hl] at huv
        exact (hb u v huv).le

theorem kruskalMergeLoop_componentInv {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (s : KruskalMergeState n k)
    (hi : KruskalComponentInv leaf s) (hp : MergeParentsIncreasing s)
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hb : ∀ e ∈ events, KruskalAllocatedBelow s e.node.val) :
    KruskalComponentInv leaf (kruskalMergeLoop events s).val := by
  induction events generalizing s with
  | nil => exact hi
  | cons e events ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp horder
    have hbound := hb e List.mem_cons_self
    have hz : s.parent e.node = none := by
      cases he : s.parent e.node with
      | none => rfl
      | some p =>
        have h1 := hp e.node p he
        have h2 := hbound.2 e.node p he
        omega
    have hi' := kruskalMergeStep_componentInv s hi e.src e.dst e.node e.weight hbound.1 hz
    obtain ⟨hp',hm'⟩ := kruskalMergeStep_parents s e.src e.dst e.node e.weight hp hbound.1
    have ht' := kruskalMergeStep_parent_bound s e.src e.dst e.node e.weight hbound.2
    apply ih (kruskalMergeStep s e.src e.dst e.node e.weight).val hi' hp' htail
    intro f hf
    exact ⟨fun r => lt_of_le_of_lt (hm' r) (hhead f hf),
      fun u v huv => lt_of_le_of_lt (ht' u v huv) (hhead f hf)⟩

theorem buildKruskalMerges_componentInv {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    KruskalComponentInv leaf (buildKruskalMerges leaf events).val := by
  have hp : MergeParentsIncreasing (kruskalMergeInit leaf).val := by
    intro u v huv
    change none = some v at huv
    cases huv
  apply kruskalMergeLoop_componentInv leaf events (kruskalMergeInit leaf).val
    (kruskalMergeInit_componentInv leaf hinj) hp horder
  intro e he
  constructor
  · exact hf e he
  · intro u v huv
    change none = some v at huv
    cases huv

end SSSP.Primitives
