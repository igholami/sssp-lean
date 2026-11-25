import SSSP.Outer.OuterGeodesicLift

/-! Semantic augmented-state bottleneck definitions and their geometric bounds. -/
set_option autoImplicit false
namespace SSSP.Outer
open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

section OuterBottleneck

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- Macro-free directed reachability in the augmented outer state graph. -/
def AugMacroFreeReachable (x y : AugState D cert hmst) : Prop :=
  ∃ q : AugStateWalk D cert hmst x y, q.isMacroFree

/-- Finite set of all `AugArcKind m` values. -/
noncomputable def allAugArcKinds (m : ℕ) : Finset (AugArcKind m) :=
  insert .enterTreeIn (insert .exitTreeOut
    (((allArcKinds m).image AugArcKind.ord) ∪
     ((Finset.univ : Finset (Fin m)).biUnion fun i => {.treeInStep i, .treeOutStep i})))

theorem mem_allAugArcKinds {m : ℕ} (k : AugArcKind m) : k ∈ allAugArcKinds m := by
  cases k with
  | ord k' =>
    simp only [allAugArcKinds, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    right; right; left; exact ⟨k', mem_allArcKinds k', rfl⟩
  | enterTreeIn => simp [allAugArcKinds]
  | treeInStep i =>
    simp only [allAugArcKinds, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    right; right; right; exact ⟨i, Or.inl rfl⟩
  | treeOutStep i =>
    simp only [allAugArcKinds, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    right; right; right; exact ⟨i, Or.inr rfl⟩
  | exitTreeOut => simp [allAugArcKinds]

/-- Every macro-free reachable pair `(x, y)` in the augmented outer state graph admits a
minimum-bottleneck macro-free directed walk. -/
theorem exists_min_augMacroFree_walk {x y : AugState D cert hmst}
    (hr : AugMacroFreeReachable D cert hmst x y) :
    ∃ q : AugStateWalk D cert hmst x y, q.isMacroFree ∧
      ∀ r : AugStateWalk D cert hmst x y, r.isMacroFree → q.maxArcLen ≤ r.maxArcLen := by
  let m' := (outerPrunedGraph D cert hmst).m
  let Kset := allAugArcKinds m'
  let N := Fintype.card (AugState D cert hmst)
  let validLists : Finset (List (AugArcKind m')) :=
    (Finset.range N).biUnion fun len =>
      (Fintype.piFinset fun _ : Fin len => Kset).image fun f => List.ofFn f
  let realized : Finset (List (AugArcKind m')) :=
    validLists.filter fun l => ∃ q : AugStateWalk D cert hmst x y, q.isMacroFree ∧ q.arcList = l
  have hmem_valid : ∀ (r : AugStateWalk D cert hmst x y),
      r.support.Nodup → r.isMacroFree → r.arcList ∈ realized := by
    intro r hnd hmf
    have hlt : r.arcList.length < N := by rw [r.arcList_length]; exact r.nodup_edges_lt hnd
    refine Finset.mem_filter.mpr ⟨?_, ⟨r, hmf, rfl⟩⟩
    rw [Finset.mem_biUnion]
    refine ⟨r.arcList.length, Finset.mem_range.mpr hlt, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin r.arcList.length => r.arcList[i],
      by simp [Kset, mem_allAugArcKinds], List.ofFn_getElem⟩
  have hne : realized.Nonempty := by
    obtain ⟨q0, hmf0⟩ := hr
    let ⟨q', hnd, _, hmf'⟩ := q0.toPath
    exact ⟨q'.arcList, hmem_valid q' hnd (hmf' hmf0)⟩
  let bottleneck : List (AugArcKind m') → ℝ :=
    fun l => l.foldr (fun k acc => max (augArcLen D cert hmst k) acc) 0
  obtain ⟨lmin, hlmin, hmin⟩ := realized.exists_min_image bottleneck hne
  obtain ⟨_, q, hqmf, hql⟩ := Finset.mem_filter.mp hlmin
  refine ⟨q, hqmf, fun r hrmf => ?_⟩
  let ⟨r', hnd, hmax_le, hmf'⟩ := r.toPath
  have hr_mem : r'.arcList ∈ realized := hmem_valid r' hnd (hmf' hrmf)
  calc q.maxArcLen = bottleneck lmin := by rw [q.maxArcLen_eq_foldr, hql]
    _ ≤ bottleneck r'.arcList := hmin r'.arcList hr_mem
    _ = r'.maxArcLen := r'.maxArcLen_eq_foldr.symm
    _ ≤ r.maxArcLen := hmax_le

/-- Minimum bottleneck among all macro-free directed walks from `x` to `y` in the augmented
outer state graph (`⊤` if unreachable). -/
noncomputable def augMinRadialBottleneck (x y : AugState D cert hmst) : WithTop ℝ :=
  if h : AugMacroFreeReachable D cert hmst x y then
    ((exists_min_augMacroFree_walk D cert hmst h).choose.maxArcLen : WithTop ℝ)
  else ⊤

theorem augMinRadialBottleneck_lt_top_iff (x y : AugState D cert hmst) :
    augMinRadialBottleneck D cert hmst x y < ⊤ ↔ AugMacroFreeReachable D cert hmst x y := by
  unfold augMinRadialBottleneck
  split_ifs with h <;> simp [h]

theorem augMinRadialBottleneck_le_walk {x y : AugState D cert hmst}
    (q : AugStateWalk D cert hmst x y) (hmf : q.isMacroFree) :
    augMinRadialBottleneck D cert hmst x y ≤ (q.maxArcLen : WithTop ℝ) := by
  have hr : AugMacroFreeReachable D cert hmst x y := ⟨q, hmf⟩
  unfold augMinRadialBottleneck
  simp only [hr, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr ((exists_min_augMacroFree_walk D cert hmst hr).choose_spec.2 q hmf)

theorem augMinRadialBottleneck_attained {x y : AugState D cert hmst} {d : ℝ}
    (hd : augMinRadialBottleneck D cert hmst x y = (d : WithTop ℝ)) :
    ∃ q : AugStateWalk D cert hmst x y, q.isMacroFree ∧ q.maxArcLen = d := by
  unfold augMinRadialBottleneck at hd
  split_ifs at hd with h
  · have heq := WithTop.coe_injective hd
    exact ⟨(exists_min_augMacroFree_walk D cert hmst h).choose,
      (exists_min_augMacroFree_walk D cert hmst h).choose_spec.1, heq⟩
  · cases hd

/-- Incoming macro reset pairs `(e, h)` reaching augmented state `z` via a macro-free walk
from the ordinary native inward head `.ord (inNativeState h)`. -/
noncomputable def augInMacroPairs (z : AugState D cert hmst) :
    Finset (Fin (outerPrunedGraph D cert hmst).m × Fin G.n) :=
  Finset.univ.filter fun p =>
    IsMacroEndpoint (outerRadialParams D cert hmst) p.1 p.2 ∧
    AugMacroFreeReachable D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState p.2)) z

/-- Outgoing macro tail pairs `(e, y)` where `y` is an ordinary state reachable from `z` via
a macro-free walk. -/
noncomputable def augOutMacroPairs (z : AugState D cert hmst) :
    Finset (Fin (outerPrunedGraph D cert hmst).m ×
      RadialParams.StateVertex (outerRadialParams D cert hmst)) :=
  Finset.univ.filter fun p =>
    IsMacroEndpoint (outerRadialParams D cert hmst) p.1
      ((outerRadialParams D cert hmst).statePhys p.2) ∧
    AugMacroFreeReachable D cert hmst z (.ord p.2)

/-- `I_0(z)` on the augmented outer state graph. -/
noncomputable def augI_0 (z : AugState D cert hmst) : WithTop ℝ :=
  if h : (augInMacroPairs D cert hmst z).Nonempty then
    (((augInMacroPairs D cert hmst z).image fun p =>
      (outerPrunedGraph D cert hmst).w p.1).min' (h.image _) : WithTop ℝ)
  else ⊤

/-- `O_0(z)` on the augmented outer state graph. -/
noncomputable def augO_0 (z : AugState D cert hmst) : WithTop ℝ :=
  if h : (augOutMacroPairs D cert hmst z).Nonempty then
    (((augOutMacroPairs D cert hmst z).image fun p =>
      (outerPrunedGraph D cert hmst).w p.1).min' (h.image _) : WithTop ℝ)
  else ⊤

/-- `B_0(z) = max(I_0(z), O_0(z))` on the augmented outer state graph. -/
noncomputable def augB_0 (z : AugState D cert hmst) : WithTop ℝ :=
  max (augI_0 D cert hmst z) (augO_0 D cert hmst z)

/-- `I_*(z)` on the augmented outer state graph. -/
noncomputable def augI_star (z : AugState D cert hmst) : WithTop ℝ :=
  (augInMacroPairs D cert hmst z).inf fun p =>
    max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst
        (.ord ((outerRadialParams D cert hmst).inNativeState p.2)) z)

/-- `O_*(z)` on the augmented outer state graph. -/
noncomputable def augO_star (z : AugState D cert hmst) : WithTop ℝ :=
  (augOutMacroPairs D cert hmst z).inf fun p =>
    max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst z (.ord p.2))

/-- `θ(z) = max(I_*(z), O_*(z))` on the augmented outer state graph. -/
noncomputable def augTheta (z : AugState D cert hmst) : WithTop ℝ :=
  max (augI_star D cert hmst z) (augO_star D cert hmst z)

private theorem finset_inf_attained' {α : Type*} (S : Finset α) (f : α → WithTop ℝ)
    (hS : S.Nonempty) : ∃ a ∈ S, S.inf f = f a := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hinf⟩ := ih hs
      rw [Finset.inf_insert, hinf]
      rcases le_total (f a) (f b) with hle | hle
      · exact ⟨a, Finset.mem_insert_self a s, inf_eq_left.mpr hle⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, inf_eq_right.mpr hle⟩
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0; exact ⟨a, Finset.mem_singleton_self a, by simp⟩

theorem augI_0_lt_top_iff (z : AugState D cert hmst) :
    augI_0 D cert hmst z < ⊤ ↔ (augInMacroPairs D cert hmst z).Nonempty := by
  unfold augI_0; split_ifs with h <;> simp [h]

theorem augO_0_lt_top_iff (z : AugState D cert hmst) :
    augO_0 D cert hmst z < ⊤ ↔ (augOutMacroPairs D cert hmst z).Nonempty := by
  unfold augO_0; split_ifs with h <;> simp [h]

theorem augI_0_attained {z : AugState D cert hmst} {d : ℝ}
    (hd : augI_0 D cert hmst z = (d : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m) (h : Fin G.n)
      (q : AugStateWalk D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState h)) z),
      IsMacroEndpoint (outerRadialParams D cert hmst) e h ∧ q.isMacroFree ∧
      (outerPrunedGraph D cert hmst).w e = d := by
  unfold augI_0 at hd
  split_ifs at hd with hne
  · have heq := WithTop.coe_injective hd
    have hmem := Finset.min'_mem
      ((augInMacroPairs D cert hmst z).image fun p => (outerPrunedGraph D cert hmst).w p.1)
      (hne.image _)
    obtain ⟨⟨e, h⟩, hp, hwe⟩ := Finset.mem_image.mp hmem
    obtain ⟨hm, q, hqmf⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨e, h, q, hm, hqmf, hwe.trans heq⟩
  · cases hd

theorem augO_0_attained {z : AugState D cert hmst} {d : ℝ}
    (hd : augO_0 D cert hmst z = (d : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m)
      (y : RadialParams.StateVertex (outerRadialParams D cert hmst))
      (q : AugStateWalk D cert hmst z (.ord y)),
      IsMacroEndpoint (outerRadialParams D cert hmst) e
        ((outerRadialParams D cert hmst).statePhys y) ∧
      q.isMacroFree ∧ (outerPrunedGraph D cert hmst).w e = d := by
  unfold augO_0 at hd
  split_ifs at hd with hne
  · have heq := WithTop.coe_injective hd
    have hmem := Finset.min'_mem
      ((augOutMacroPairs D cert hmst z).image fun p => (outerPrunedGraph D cert hmst).w p.1)
      (hne.image _)
    obtain ⟨⟨e, y⟩, hp, hwe⟩ := Finset.mem_image.mp hmem
    obtain ⟨hm, q, hqmf⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨e, y, q, hm, hqmf, hwe.trans heq⟩
  · cases hd

theorem augI_0_le_of_pair {z : AugState D cert hmst}
    {e : Fin (outerPrunedGraph D cert hmst).m} {h : Fin G.n}
    (hm : IsMacroEndpoint (outerRadialParams D cert hmst) e h)
    (hr : AugMacroFreeReachable D cert hmst
      (.ord ((outerRadialParams D cert hmst).inNativeState h)) z) :
    augI_0 D cert hmst z ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  have hmem : (e, h) ∈ augInMacroPairs D cert hmst z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hr⟩
  have hne : (augInMacroPairs D cert hmst z).Nonempty := ⟨(e, h), hmem⟩
  unfold augI_0; simp only [hne, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))

theorem augO_0_le_of_pair {z : AugState D cert hmst}
    {e : Fin (outerPrunedGraph D cert hmst).m}
    {y : RadialParams.StateVertex (outerRadialParams D cert hmst)}
    (hm : IsMacroEndpoint (outerRadialParams D cert hmst) e
      ((outerRadialParams D cert hmst).statePhys y))
    (hr : AugMacroFreeReachable D cert hmst z (.ord y)) :
    augO_0 D cert hmst z ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  have hmem : (e, y) ∈ augOutMacroPairs D cert hmst z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hr⟩
  have hne : (augOutMacroPairs D cert hmst z).Nonempty := ⟨(e, y), hmem⟩
  unfold augO_0; simp only [hne, ↓reduceDIte]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem))

theorem augI_star_le_of_walk {z : AugState D cert hmst}
    {e : Fin (outerPrunedGraph D cert hmst).m} {h : Fin G.n}
    (hm : IsMacroEndpoint (outerRadialParams D cert hmst) e h)
    (q : AugStateWalk D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState h)) z)
    (hq : q.isMacroFree) :
    augI_star D cert hmst z ≤ (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
  have hmem : (e, h) ∈ augInMacroPairs D cert hmst z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, q, hq⟩
  have h1 := Finset.inf_le (f := fun p : Fin (outerPrunedGraph D cert hmst).m × Fin G.n =>
    max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst
        (.ord ((outerRadialParams D cert hmst).inNativeState p.2)) z)) hmem
  have h2 := augMinRadialBottleneck_le_walk D cert hmst q hq
  calc augI_star D cert hmst z
      ≤ max ((outerPrunedGraph D cert hmst).w e : WithTop ℝ)
          (augMinRadialBottleneck D cert hmst
            (.ord ((outerRadialParams D cert hmst).inNativeState h)) z) := h1
    _ ≤ max ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) (q.maxArcLen : WithTop ℝ) :=
        max_le_max_left _ h2
    _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := rfl

theorem augO_star_le_of_walk {z : AugState D cert hmst}
    {e : Fin (outerPrunedGraph D cert hmst).m}
    {y : RadialParams.StateVertex (outerRadialParams D cert hmst)}
    (hm : IsMacroEndpoint (outerRadialParams D cert hmst) e
      ((outerRadialParams D cert hmst).statePhys y))
    (q : AugStateWalk D cert hmst z (.ord y)) (hq : q.isMacroFree) :
    augO_star D cert hmst z ≤ (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := by
  have hmem : (e, y) ∈ augOutMacroPairs D cert hmst z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, q, hq⟩
  have h1 := Finset.inf_le (f := fun p : Fin (outerPrunedGraph D cert hmst).m ×
      RadialParams.StateVertex (outerRadialParams D cert hmst) =>
    max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst z (.ord p.2))) hmem
  have h2 := augMinRadialBottleneck_le_walk D cert hmst q hq
  calc augO_star D cert hmst z
      ≤ max ((outerPrunedGraph D cert hmst).w e : WithTop ℝ)
          (augMinRadialBottleneck D cert hmst z (.ord y)) := h1
    _ ≤ max ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) (q.maxArcLen : WithTop ℝ) :=
        max_le_max_left _ h2
    _ = (max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen : WithTop ℝ) := rfl

theorem augI_star_lt_top_iff (z : AugState D cert hmst) :
    augI_star D cert hmst z < ⊤ ↔ (augInMacroPairs D cert hmst z).Nonempty := by
  constructor
  · intro hlt
    by_contra hemp
    have h0 : augInMacroPairs D cert hmst z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    unfold augI_star at hlt; rw [h0, Finset.inf_empty] at hlt; exact lt_irrefl ⊤ hlt
  · intro ⟨⟨e, h⟩, hp⟩
    obtain ⟨hm, q, hq⟩ := (Finset.mem_filter.mp hp).2
    exact lt_of_le_of_lt (augI_star_le_of_walk D cert hmst hm q hq) (WithTop.coe_lt_top _)

theorem augO_star_lt_top_iff (z : AugState D cert hmst) :
    augO_star D cert hmst z < ⊤ ↔ (augOutMacroPairs D cert hmst z).Nonempty := by
  constructor
  · intro hlt
    by_contra hemp
    have h0 : augOutMacroPairs D cert hmst z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    unfold augO_star at hlt; rw [h0, Finset.inf_empty] at hlt; exact lt_irrefl ⊤ hlt
  · intro ⟨⟨e, y⟩, hp⟩
    obtain ⟨hm, q, hq⟩ := (Finset.mem_filter.mp hp).2
    exact lt_of_le_of_lt (augO_star_le_of_walk D cert hmst hm q hq) (WithTop.coe_lt_top _)

theorem augI_star_attained {z : AugState D cert hmst} {d : ℝ}
    (hd : augI_star D cert hmst z = (d : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m) (h : Fin G.n)
      (q : AugStateWalk D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState h)) z),
      IsMacroEndpoint (outerRadialParams D cert hmst) e h ∧ q.isMacroFree ∧
      max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen = d := by
  have hlt : augI_star D cert hmst z < ⊤ := by rw [hd]; exact WithTop.coe_lt_top d
  have hne := (augI_star_lt_top_iff D cert hmst z).mp hlt
  obtain ⟨⟨e, h⟩, hp, hinf⟩ := finset_inf_attained' (augInMacroPairs D cert hmst z)
    (fun p => max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst
        (.ord ((outerRadialParams D cert hmst).inNativeState p.2)) z)) hne
  obtain ⟨hm, hr⟩ := (Finset.mem_filter.mp hp).2
  have hbt_lt : augMinRadialBottleneck D cert hmst
      (.ord ((outerRadialParams D cert hmst).inNativeState h)) z < ⊤ :=
    (augMinRadialBottleneck_lt_top_iff D cert hmst _ _).mpr hr
  obtain ⟨b', hb'⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hbt_lt)
  obtain ⟨q, hqmf, hqmax⟩ := augMinRadialBottleneck_attained D cert hmst hb'.symm
  refine ⟨e, h, q, hm, hqmf, ?_⟩
  change augI_star D cert hmst z = _ at hinf
  rw [hd, ← hb', ← WithTop.coe_max] at hinf
  rw [hqmax]; exact (WithTop.coe_injective hinf).symm

theorem augO_star_attained {z : AugState D cert hmst} {d : ℝ}
    (hd : augO_star D cert hmst z = (d : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m)
      (y : RadialParams.StateVertex (outerRadialParams D cert hmst))
      (q : AugStateWalk D cert hmst z (.ord y)),
      IsMacroEndpoint (outerRadialParams D cert hmst) e
        ((outerRadialParams D cert hmst).statePhys y) ∧
      q.isMacroFree ∧ max ((outerPrunedGraph D cert hmst).w e) q.maxArcLen = d := by
  have hlt : augO_star D cert hmst z < ⊤ := by rw [hd]; exact WithTop.coe_lt_top d
  have hne := (augO_star_lt_top_iff D cert hmst z).mp hlt
  obtain ⟨⟨e, y⟩, hp, hinf⟩ := finset_inf_attained' (augOutMacroPairs D cert hmst z)
    (fun p => max ((outerPrunedGraph D cert hmst).w p.1 : WithTop ℝ)
      (augMinRadialBottleneck D cert hmst z (.ord p.2))) hne
  obtain ⟨hm, hr⟩ := (Finset.mem_filter.mp hp).2
  have hbt_lt : augMinRadialBottleneck D cert hmst z (.ord y) < ⊤ :=
    (augMinRadialBottleneck_lt_top_iff D cert hmst _ _).mpr hr
  obtain ⟨b', hb'⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hbt_lt)
  obtain ⟨q, hqmf, hqmax⟩ := augMinRadialBottleneck_attained D cert hmst hb'.symm
  refine ⟨e, y, q, hm, hqmf, ?_⟩
  change augO_star D cert hmst z = _ at hinf
  rw [hd, ← hb', ← WithTop.coe_max] at hinf
  rw [hqmax]; exact (WithTop.coe_injective hinf).symm

theorem augI_0_le_augI_star (z : AugState D cert hmst) :
    augI_0 D cert hmst z ≤ augI_star D cert hmst z := by
  cases h : augI_star D cert hmst z with
  | top => exact le_top
  | coe d =>
    obtain ⟨e, h', q, hm, hqmf, hmax⟩ := augI_star_attained D cert hmst h
    calc augI_0 D cert hmst z
        ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) :=
          augI_0_le_of_pair D cert hmst hm ⟨q, hqmf⟩
      _ ≤ (d : WithTop ℝ) := WithTop.coe_le_coe.mpr (hmax ▸ le_max_left _ _)

theorem augO_0_le_augO_star (z : AugState D cert hmst) :
    augO_0 D cert hmst z ≤ augO_star D cert hmst z := by
  cases h : augO_star D cert hmst z with
  | top => exact le_top
  | coe d =>
    obtain ⟨e, y, q, hm, hqmf, hmax⟩ := augO_star_attained D cert hmst h
    calc augO_0 D cert hmst z
        ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) :=
          augO_0_le_of_pair D cert hmst hm ⟨q, hqmf⟩
      _ ≤ (d : WithTop ℝ) := WithTop.coe_le_coe.mpr (hmax ▸ le_max_left _ _)

theorem augB_0_lt_top_iff_augTheta_lt_top (z : AugState D cert hmst) :
    augB_0 D cert hmst z < ⊤ ↔ augTheta D cert hmst z < ⊤ := by
  unfold augB_0 augTheta
  rw [max_lt_iff, max_lt_iff, augI_0_lt_top_iff, augO_0_lt_top_iff,
    augI_star_lt_top_iff, augO_star_lt_top_iff]

theorem augB_0_le_augTheta (z : AugState D cert hmst) :
    augB_0 D cert hmst z ≤ augTheta D cert hmst z :=
  max_le_max (augI_0_le_augI_star D cert hmst z) (augO_0_le_augO_star D cert hmst z)

/-- Helper for Lemma 8.2: every macro-free walk from an ordinary state `ox₀` to a special inward
tree state `treeIn v` passes through an entering ordinary state `ox` with `D.r v ≤ D.r (phys ox)`. -/
private theorem treeIn_entry_ord {a : AugState D cert hmst}
    {v : { v : Fin G.n // v ∉ D.A }}
    (p : AugStateWalk D cert hmst a (.treeIn v)) (hmf : p.isMacroFree) :
    (∃ u : { u : Fin G.n // u ∉ D.A }, a = .treeIn u ∧ D.r v.1 ≤ D.r u.1) ∨
    (∃ ox : RadialParams.StateVertex (outerRadialParams D cert hmst),
      AugMacroFreeReachable D cert hmst a (.ord ox) ∧
      AugMacroFreeReachable D cert hmst (.ord ox) (.treeIn v) ∧
      D.r v.1 ≤ D.r ((outerRadialParams D cert hmst).statePhys ox)) := by
  have hgen : ∀ {x y : AugState D cert hmst} (w : AugStateWalk D cert hmst x y),
      w.isMacroFree →
      ∀ (v : { v : Fin G.n // v ∉ D.A }), y = .treeIn v →
      (∃ u : { u : Fin G.n // u ∉ D.A }, x = .treeIn u ∧ D.r v.1 ≤ D.r u.1) ∨
      (∃ ox : RadialParams.StateVertex (outerRadialParams D cert hmst),
        AugMacroFreeReachable D cert hmst x (.ord ox) ∧
        AugMacroFreeReachable D cert hmst (.ord ox) (.treeIn v) ∧
        D.r v.1 ≤ D.r ((outerRadialParams D cert hmst).statePhys ox)) := by
    intro x y w
    induction w with
    | nil x =>
      intro _ v hy; subst hy; exact Or.inl ⟨v, rfl, le_refl _⟩
    | cons k harc rest ih =>
      intro ⟨hnm, hrmf⟩ v hy
      rcases ih hrmf v hy with ⟨u, rfl, hvu⟩ | ⟨ox, hr1, hr2, hrox⟩
      · cases k with
        | ord _ => obtain ⟨_, _, _, hEq, _⟩ := harc; cases hEq
        | enterTreeIn =>
          rcases harc with ⟨ox, u', rfl, hu', hphys, hxin⟩
          have heq : u' = u := AugState.treeIn.inj hu'.symm
          subst heq
          subst hy
          right
          refine ⟨ox, ⟨.nil _, trivial⟩,
            ⟨.cons .enterTreeIn ⟨ox, u', rfl, rfl, hphys, hxin⟩ rest, ⟨rfl, hrmf⟩⟩, ?_⟩
          rw [hphys]; exact hvu
        | treeInStep i =>
          obtain ⟨w₀, rfl, rfl, hor⟩ := harc
          rcases hor with ⟨hwu, hEq⟩ | ⟨_, hEq⟩
          · have hu_eq : (⟨ownerParent D w₀.1 w₀.2, hwu⟩ : { x : Fin G.n // x ∉ D.A }) = u :=
              AugState.treeIn.inj hEq.symm
            left
            refine ⟨w₀, rfl, hvu.trans ?_⟩
            rw [← hu_eq]
            exact (ownerParentEdge_spec D w₀.2).2.2.2.2.2
          · cases hEq
        | treeOutStep _ => obtain ⟨_, hEq, _, _⟩ := harc; cases hEq
        | exitTreeOut => obtain ⟨_, _, hEq⟩ := harc; cases hEq
      · right
        obtain ⟨q1, hq1⟩ := hr1
        exact ⟨ox, ⟨.cons k harc q1, ⟨hnm, hq1⟩⟩, hr2, hrox⟩
  exact hgen p hmf v rfl

/-- Helper for Lemma 8.2: every macro-free walk from a special outward tree state `treeOut v`
to an ordinary state `oy₀` exits through an ordinary state `ox` with `D.r v ≤ D.r (phys ox)`. -/
private theorem treeOut_exit_ord {b' : AugState D cert hmst}
    {v : { v : Fin G.n // v ∉ D.A }}
    (p : AugStateWalk D cert hmst (.treeOut v) b') (hmf : p.isMacroFree) :
    (∃ u : { u : Fin G.n // u ∉ D.A }, b' = .treeOut u ∧ D.r v.1 ≤ D.r u.1) ∨
    (∃ ox : RadialParams.StateVertex (outerRadialParams D cert hmst),
      AugMacroFreeReachable D cert hmst (.treeOut v) (.ord ox) ∧
      AugMacroFreeReachable D cert hmst (.ord ox) b' ∧
      D.r v.1 ≤ D.r ((outerRadialParams D cert hmst).statePhys ox)) := by
  have hgen : ∀ {x y : AugState D cert hmst} (w : AugStateWalk D cert hmst x y),
      w.isMacroFree →
      ∀ (v : { v : Fin G.n // v ∉ D.A }), x = .treeOut v →
      (∃ u : { u : Fin G.n // u ∉ D.A }, y = .treeOut u ∧ D.r v.1 ≤ D.r u.1) ∨
      (∃ ox : RadialParams.StateVertex (outerRadialParams D cert hmst),
        AugMacroFreeReachable D cert hmst (.treeOut v) (.ord ox) ∧
        AugMacroFreeReachable D cert hmst (.ord ox) y ∧
        D.r v.1 ≤ D.r ((outerRadialParams D cert hmst).statePhys ox)) := by
    intro x y w
    induction w with
    | nil x =>
      intro _ v hx; subst hx; exact Or.inl ⟨v, rfl, le_refl _⟩
    | cons k harc rest ih =>
      intro ⟨hnm, hrmf⟩ v hx
      subst hx
      cases k with
      | ord _ => obtain ⟨_, _, hEq, _, _⟩ := harc; cases hEq
      | enterTreeIn => obtain ⟨_, _, hEq, _, _, _⟩ := harc; cases hEq
      | treeInStep _ => obtain ⟨_, hEq, _, _⟩ := harc; cases hEq
      | exitTreeOut =>
        rcases harc with ⟨v', hv', hy_eq⟩
        have hv_eq : v' = v := AugState.treeOut.inj hv'.symm
        subst hv_eq
        subst hy_eq
        right
        refine ⟨(outerRadialParams D cert hmst).outNativeState v'.1,
          ⟨.cons .exitTreeOut ⟨v', rfl, rfl⟩ (.nil _), ?_⟩,
          ⟨rest, hrmf⟩, le_refl _⟩
        simp [AugStateWalk.isMacroFree, AugArcKind.isMacro]
      | treeOutStep i =>
        obtain ⟨w₀, rfl, rfl, hor⟩ := harc
        rcases hor with ⟨hwv, hEq⟩ | ⟨_, hEq⟩
        · have hv_eq : v = ⟨ownerParent D w₀.1 w₀.2, hwv⟩ := AugState.treeOut.inj hEq
          have hr_vw : D.r v.1 ≤ D.r w₀.1 := by
            rw [hv_eq]; exact (ownerParentEdge_spec D w₀.2).2.2.2.2.2
          rcases ih hrmf w₀ rfl with ⟨u, rfl, hwu⟩ | ⟨ox, hr1, hr2, hrox⟩
          · exact Or.inl ⟨u, rfl, hr_vw.trans hwu⟩
          · obtain ⟨q1, hq1⟩ := hr1
            refine Or.inr ⟨ox, ⟨.cons (.treeOutStep (ownerParentPrunedEdge D cert hmst w₀.1 w₀.2))
              ⟨w₀, rfl, rfl, Or.inl ⟨hwv, hEq⟩⟩ q1, ?_⟩, hr2, hr_vw.trans hrox⟩
            simp [AugStateWalk.isMacroFree, AugArcKind.isMacro, hq1]
        · cases hEq
  exact hgen p hmf v rfl

/-- **Lemma 8.2 (`lem:outer-bottleneck`)**:
In the augmented outer radial state graph with `K = 16` and hop bound `D.h`:
1. `augB_0 z < ⊤ ↔ augTheta z < ⊤`.
2. Whenever `augB_0 z = (b0 : ℝ)` and `augTheta z = (th : ℝ)`:
   - `D.r (augPhys z) ≤ th`,
   - `b0 ≤ th ≤ 4 * 16^2 * D.h * b0`. -/
theorem outer_bottleneck (z : AugState D cert hmst) :
    (augB_0 D cert hmst z < ⊤ ↔ augTheta D cert hmst z < ⊤) ∧
    (∀ (b0 th : ℝ), augB_0 D cert hmst z = (b0 : WithTop ℝ) →
      augTheta D cert hmst z = (th : WithTop ℝ) →
      D.r (augPhys D cert hmst z) ≤ th ∧
      b0 ≤ th ∧
      th ≤ 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * b0) := by
  let G' := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  refine ⟨augB_0_lt_top_iff_augTheta_lt_top D cert hmst z, fun b0 th hb0 hth => ?_⟩
  -- 1. `b0 ≤ th`:
  have hb0_le_th : b0 ≤ th := by
    have := augB_0_le_augTheta D cert hmst z
    rw [hb0, hth] at this
    exact WithTop.coe_le_coe.mp this
  -- 2. `D.r (augPhys z) ≤ th`:
  have hrz_le_th : D.r (augPhys D cert hmst z) ≤ th := by
    have hI_le : augI_star D cert hmst z ≤ (th : WithTop ℝ) := by
      rw [← hth]; exact le_max_left _ _
    obtain ⟨di, hdi⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top th)))
    have hdi_le : di ≤ th := WithTop.coe_le_coe.mp (hdi ▸ hI_le)
    obtain ⟨e, h, q, hm, _, hmax⟩ := augI_star_attained D cert hmst hdi.symm
    have hne_own : D.owner (G'.u e) ≠ D.owner (G'.v e) :=
      ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e)).mp hm.1).1
    have hrh : D.r h ≤ G'.w e := by
      have hint := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert e) (Or.inl ⟨rfl, rfl⟩) hne_own
      rcases hm.2 with rfl | rfl; exact hint.1; exact hint.2.1
    have hstep_r : ∀ {x y : AugState D cert hmst} (w : AugStateWalk D cert hmst x y),
        D.r (augPhys D cert hmst x) ≤ th → w.maxArcLen ≤ th → D.r (augPhys D cert hmst y) ≤ th := by
      intro x y w
      induction w with
      | nil _ => intro hx _; exact hx
      | cons k harc rest ih =>
        rename_i x₀ y₀ z₀
        intro hx₀ hmax_w
        have hk_le : augArcLen D cert hmst k ≤ th := le_trans (le_max_left _ _) hmax_w
        have hr_le : rest.maxArcLen ≤ th := le_trans (le_max_right _ _) hmax_w
        apply ih _ hr_le
        by_cases hsame : D.r (augPhys D cert hmst x₀) = D.r (augPhys D cert hmst y₀)
        · rw [← hsame]; exact hx₀
        · cases k with
          | enterTreeIn =>
            obtain ⟨ox, v, rfl, rfl, hp, _⟩ := harc
            exact absurd (congrArg D.r hp) hsame
          | exitTreeOut =>
            obtain ⟨v, rfl, rfl⟩ := harc
            exact absurd rfl hsame
          | treeInStep i =>
            obtain ⟨v, rfl, rfl, hor⟩ := harc
            have hst := (ownerParentEdge_spec D v.2).2.1
            have hstep' : G.toMultigraph.EdgeStep (augPhys D cert hmst (.treeIn v))
                (augPhys D cert hmst y₀) (ownerParentEdge D v.1 v.2) := by
              rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;> exact hst
            have hdiff := (D.diff_r_bounds hmst hstep' hsame).2
            rw [← ownerParentPrunedEdge_w D cert hmst v.2] at hdiff
            exact hdiff.trans hk_le
          | treeOutStep i =>
            obtain ⟨v, rfl, rfl, hor⟩ := harc
            have hst := G.toMultigraph.edgeStep_symm (ownerParentEdge_spec D v.2).2.1
            have hstep' : G.toMultigraph.EdgeStep (augPhys D cert hmst x₀)
                (augPhys D cert hmst (.treeOut v)) (ownerParentEdge D v.1 v.2) := by
              rcases hor with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;> exact hst
            have hdiff := (D.diff_r_bounds hmst hstep' hsame).2
            rw [← ownerParentPrunedEdge_w D cert hmst v.2] at hdiff
            exact hdiff.trans hk_le
          | ord k' =>
            obtain ⟨ox, oy, rfl, rfl, hk'⟩ := harc
            cases k' with
            | phaseSwitch => exact absurd (congrArg D.r hk'.1) hsame
            | intrastate f | nearTransfer f | farTransfer f | pivotRadial f | macroReset f =>
              have hst : G.toMultigraph.EdgeStep (P.statePhys ox) (P.statePhys oy)
                  (outerPrunedOrigEdge D cert f) := hk'.2.1
              have hdiff := (D.diff_r_bounds hmst hst hsame).2
              exact hdiff.trans hk_le
    exact hstep_r q (hrh.trans ((le_max_left _ _).trans (hmax.trans_le hdi_le)))
      ((le_max_right _ _).trans (hmax.trans_le hdi_le))
  -- 3. `th ≤ 4 * 16^2 * D.h * b0`:
  have hI0_le : augI_0 D cert hmst z ≤ (b0 : WithTop ℝ) := by rw [← hb0]; exact le_max_left _ _
  have hO0_le : augO_0 D cert hmst z ≤ (b0 : WithTop ℝ) := by rw [← hb0]; exact le_max_right _ _
  obtain ⟨di0, hdi0⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI0_le (WithTop.coe_lt_top b0)))
  obtain ⟨do0, hdo0⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO0_le (WithTop.coe_lt_top b0)))
  have hdi0_le : di0 ≤ b0 := WithTop.coe_le_coe.mp (hdi0 ▸ hI0_le)
  have hdo0_le : do0 ≤ b0 := WithTop.coe_le_coe.mp (hdo0 ▸ hO0_le)
  obtain ⟨e_in, h_in, q_in, hm_in, hmf_in, hwe_in⟩ := augI_0_attained D cert hmst hdi0.symm
  obtain ⟨e_out, y_out, q_out, hm_out, hmf_out, hwe_out⟩ := augO_0_attained D cert hmst hdo0.symm
  have hb0_pos : 0 < b0 := by have := G'.w_pos e_in; linarith
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  -- Macro endpoints satisfy `J ≤ D.h * b0`:
  have hJ_hin : J D cert h_in ≤ (D.h : ℝ) * b0 := by
    have hne := ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e_in)).mp hm_in.1).1
    have hint := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert e_in) (Or.inl ⟨rfl, rfl⟩) hne
    have hrh : D.r h_in ≤ b0 := by
      have h1 : D.r h_in ≤ G'.w e_in := by rcases hm_in.2 with rfl | rfl; exact hint.1; exact hint.2.1
      linarith
    have ⟨_, hJR, hRh⟩ := J_sandwich D cert hmst h_in
    exact (hJR.trans hRh).trans (mul_le_mul_of_nonneg_left hrh hh_nn)
  have hJ_yout : J D cert (P.statePhys y_out) ≤ (D.h : ℝ) * b0 := by
    have hne := ((isOuterMacro_iff D cert (outerPrunedOrigEdge D cert e_out)).mp hm_out.1).1
    have hint := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert e_out) (Or.inl ⟨rfl, rfl⟩) hne
    have hry : D.r (P.statePhys y_out) ≤ b0 := by
      have h1 : D.r (P.statePhys y_out) ≤ G'.w e_out := by
        rcases hm_out.2 with h1 | h2 <;> [rw [← h1]; rw [← h2]] <;> [exact hint.1; exact hint.2.1]
      linarith
    have ⟨_, hJR, hRh⟩ := J_sandwich D cert hmst (P.statePhys y_out)
    exact (hJR.trans hRh).trans (mul_le_mul_of_nonneg_left hry hh_nn)
  -- Bound `J (phys ox) ≤ 16^2 * D.h * b0` for every ordinary state `ox` between `inNative h_in` and `y_out`:
  have hmid_J_le : ∀ (ox : RadialParams.StateVertex P),
      AugMacroFreeReachable D cert hmst (.ord (P.inNativeState h_in)) (.ord ox) →
      AugMacroFreeReachable D cert hmst (.ord ox) (.ord y_out) →
      J D cert (P.statePhys ox) ≤ (16 : ℝ) ^ 2 * (D.h : ℝ) * b0 := by
    intro ox ⟨w₁, hmf₁⟩ ⟨w₂, hmf₂⟩
    by_cases hx_piv : P.statePhys ox ∈ P.pivots
    · rw [J_eq_zero_of_mem_A D cert hx_piv]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hh_nn) (le_of_lt hb0_pos)
    · have hx_pos : 0 < P.coord (P.statePhys ox) := (P.coord_pos_iff _).mpr hx_piv
      by_cases hxin : P.stateIsInward ox = true
      · -- `ox` has `augPhase = 0`, so `inNativeState h_in` also has `augPhase = 0`!
        have hpot1 := augMacroFree_walk_pot_le D cert hmst w₁ hmf₁
        have hph_x : augPhase D cert hmst (.ord ox) = 0 := by
          simp only [augPhase, P, hxin, hx_piv, ↓reduceIte]
        have hph_in_le : augPhase D cert hmst (.ord (P.inNativeState h_in)) ≤ 0 := by
          rcases hpot1 with heq | hlt
          · have h1 := congrArg Prod.fst heq; dsimp only [augPot] at h1; omega
          · rcases hlt with h1 | ⟨h1, _⟩ <;> dsimp only [augPot] at h1 <;> omega
        have hhin_notpiv : h_in ∉ P.pivots := by
          intro hp
          have h1 : augPhase D cert hmst (.ord (P.inNativeState h_in)) = 2 := by
            have hin1 : P.stateIsInward (P.inNativeState h_in) = true := rfl
            have hp1 : P.statePhys (P.inNativeState h_in) ∈ P.pivots := hp
            simp only [augPhase, P, hin1, hp1, ↓reduceIte]
          omega
        have hhin_pos : 0 < P.coord h_in := (P.coord_pos_iff h_in).mpr hhin_notpiv
        have hbot_le : P.stateBottom ox ≤ P.stateBottom (P.inNativeState h_in) := by
          have hsx : augScore D cert hmst (.ord ox) = -P.stateBottom ox := by
            simp only [augScore, RadialParams.stateSignedBottom, P, hx_piv, hxin, ↓reduceIte]
          have hsi : augScore D cert hmst (.ord (P.inNativeState h_in)) =
              -P.stateBottom (P.inNativeState h_in) := by
            have hin1 : P.stateIsInward (P.inNativeState h_in) = true := rfl
            have hp1 : P.statePhys (P.inNativeState h_in) ∉ P.pivots := hhin_notpiv
            simp only [augScore, RadialParams.stateSignedBottom, P, hp1, hin1, ↓reduceIte]
          rcases hpot1 with heq | hlt
          · have h2 := congrArg Prod.snd heq; dsimp only [augPot] at h2; rw [hsx, hsi] at h2; linarith
          · rcases hlt with h1 | ⟨_, h2⟩
            · dsimp only [augPot] at h1; omega
            · dsimp only [augPot] at h2; rw [hsx, hsi] at h2; linarith
        have ⟨_, hx_lt⟩ := P.inward_state_bounds hx_pos hxin
        have ⟨hi_lo, _⟩ := P.inward_state_bounds (z := P.inNativeState h_in) hhin_pos rfl
        change P.coord (P.statePhys ox) ≤ (16 : ℝ) ^ 2 * (D.h : ℝ) * b0
        have hK16 : (P.K : ℝ) = 16 := by norm_num [P]
        rw [hK16] at hx_lt
        have h1 : (16 : ℝ) ^ 2 * P.stateBottom ox ≤ (16 : ℝ) ^ 2 * P.coord h_in :=
          mul_le_mul_of_nonneg_left (hbot_le.trans hi_lo) (sq_nonneg _)
        have h2 : (16 : ℝ) ^ 2 * P.coord h_in ≤ (16 : ℝ) ^ 2 * ((D.h : ℝ) * b0) :=
          mul_le_mul_of_nonneg_left hJ_hin (sq_nonneg _)
        linarith
      · -- `ox` has `augPhase = 5`, so `y_out` also has `augPhase = 5`!
        have hxout : P.stateIsOutward ox = true := by
          cases hk : ox.1.2 <;> simp [RadialParams.stateIsInward, RadialParams.stateIsOutward,
            CopyKind.isInward, CopyKind.isOutward, hk] at hxin ⊢
        have hpot2 := augMacroFree_walk_pot_le D cert hmst w₂ hmf₂
        have hph_x : augPhase D cert hmst (.ord ox) = 5 := by
          dsimp only [augPhase]
          rw [ite_eq_right (fun h => absurd h hxin), ite_eq_right (fun h => absurd h hx_piv)]
        have hph_out_ge : 5 ≤ augPhase D cert hmst (.ord y_out) := by
          rcases hpot2 with heq | hlt
          · have h1 := congrArg Prod.fst heq; dsimp only [augPot] at h1; omega
          · rcases hlt with h1 | ⟨h1, _⟩ <;> dsimp only [augPot] at h1 <;> omega
        have hy_out_phase : P.stateIsInward y_out = false ∧ P.statePhys y_out ∉ P.pivots := by
          simp only [augPhase] at hph_out_ge
          split_ifs at hph_out_ge with h1 h2 h3 <;> try omega
          exact ⟨Bool.eq_false_iff.mpr h1, h3⟩
        have hy_out_out : P.stateIsOutward y_out = true := by
          cases hk : y_out.1.2 <;> simp [RadialParams.stateIsInward, RadialParams.stateIsOutward,
            CopyKind.isInward, CopyKind.isOutward, hk] at hy_out_phase ⊢
        have hy_pos : 0 < P.coord (P.statePhys y_out) := (P.coord_pos_iff _).mpr hy_out_phase.2
        have hbot_le : P.stateBottom ox ≤ P.stateBottom y_out := by
          have hsx : augScore D cert hmst (.ord ox) = P.stateBottom ox := by
            dsimp only [augScore, RadialParams.stateSignedBottom]
            rw [ite_eq_right (fun h => absurd h hx_piv), ite_eq_right (fun h => absurd h hxin)]
          have hsy : augScore D cert hmst (.ord y_out) = P.stateBottom y_out := by
            have hny : P.stateIsInward y_out ≠ true := by rw [hy_out_phase.1]; exact Bool.false_ne_true
            dsimp only [augScore, RadialParams.stateSignedBottom]
            rw [ite_eq_right (fun h => absurd h hy_out_phase.2), ite_eq_right (fun h => absurd h hny)]
          rcases hpot2 with heq | hlt
          · have h2 := congrArg Prod.snd heq; dsimp only [augPot] at h2; rw [hsx, hsy] at h2; linarith
          · rcases hlt with h1 | ⟨_, h2⟩
            · exfalso; have := augPhase_le_five D cert hmst (.ord y_out); dsimp only [augPot] at h1; omega
            · dsimp only [augPot] at h2; rw [hsx, hsy] at h2; linarith
        have ⟨_, hx_lt⟩ := P.outward_state_bounds hx_pos hxout
        have ⟨hy_lo, _⟩ := P.outward_state_bounds hy_pos hy_out_out
        have hK16 : (P.K : ℝ) = 16 := by norm_num [P]
        rw [hK16] at hx_lt hy_lo
        change P.coord (P.statePhys ox) ≤ (16 : ℝ) ^ 2 * (D.h : ℝ) * b0
        have h1 : (16 : ℝ) * P.stateBottom ox ≤ (16 : ℝ) * ((16 : ℝ) * P.coord (P.statePhys y_out)) :=
          mul_le_mul_of_nonneg_left (hbot_le.trans hy_lo) (by norm_num)
        have h2 : (16 : ℝ) ^ 2 * P.coord (P.statePhys y_out) ≤ (16 : ℝ) ^ 2 * ((D.h : ℝ) * b0) :=
          mul_le_mul_of_nonneg_left hJ_yout (sq_nonneg _)
        linarith
  -- Bound every arc of any macro-free walk `w` lying between `.ord (inNative h_in)` and `.ord y_out`:
  let B : ℝ := 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) * b0
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh_nn) (le_of_lt hb0_pos)
  have hwalk_max_le : ∀ {x y : AugState D cert hmst} (w : AugStateWalk D cert hmst x y),
      w.isMacroFree →
      AugMacroFreeReachable D cert hmst (.ord (P.inNativeState h_in)) x →
      AugMacroFreeReachable D cert hmst y (.ord y_out) →
      w.maxArcLen ≤ B := by
    intro x y w
    induction w with
    | nil _ => intro _ _ _; exact hB_nn
    | cons k harc rest ih =>
      rename_i x₀ y₀ z₀
      intro ⟨hnm, hrmf⟩ hx₀_r hz₀_r
      have hy₀_r : AugMacroFreeReachable D cert hmst (.ord (P.inNativeState h_in)) y₀ := by
        obtain ⟨p, hpmf⟩ := hx₀_r
        exact ⟨p.append (.cons k harc (.nil y₀)),
          (AugStateWalk.isMacroFree_append _ _).mpr ⟨hpmf, hnm, trivial⟩⟩
      have hx₀_out : AugMacroFreeReachable D cert hmst x₀ (.ord y_out) := by
        obtain ⟨p, hpmf⟩ := hz₀_r
        exact ⟨.cons k harc (rest.append p),
          ⟨hnm, (AugStateWalk.isMacroFree_append _ _).mpr ⟨hrmf, hpmf⟩⟩⟩
      have hy₀_out : AugMacroFreeReachable D cert hmst y₀ (.ord y_out) := by
        obtain ⟨p, hpmf⟩ := hz₀_r
        exact ⟨rest.append p, (AugStateWalk.isMacroFree_append _ _).mpr ⟨hrmf, hpmf⟩⟩
      have hrest := ih hrmf hy₀_r hz₀_r
      apply max_le _ hrest
      cases k with
      | enterTreeIn => exact hB_nn
      | exitTreeOut => exact hB_nn
      | treeInStep i =>
        obtain ⟨v, rfl, rfl, _⟩ := harc
        obtain ⟨p_in, hp_in⟩ := hx₀_r
        rcases treeIn_entry_ord D cert hmst p_in hp_in with ⟨_, hEq, _⟩ | ⟨ox, hr1, hr2, hrv_ox⟩
        · cases hEq
        · have hox_out : AugMacroFreeReachable D cert hmst (.ord ox) (.ord y_out) := by
            obtain ⟨q1, hq1⟩ := hr2; obtain ⟨q2, hq2⟩ := hx₀_out
            exact ⟨q1.append q2, (AugStateWalk.isMacroFree_append _ _).mpr ⟨hq1, hq2⟩⟩
          have hJox := hmid_J_le ox hr1 hox_out
          have hrox_J := (J_sandwich D cert hmst (P.statePhys ox)).1
          have hw_le_rv : augArcLen D cert hmst (.treeInStep (ownerParentPrunedEdge D cert hmst v.1 v.2)) ≤ D.r v.1 := by
            simp only [augArcLen, ownerParentPrunedEdge_w]
            exact (ownerParentEdge_spec D v.2).2.2.2.2.1
          have h16_nn : 0 ≤ (16 : ℝ) ^ 2 * (D.h : ℝ) * b0 :=
            mul_nonneg (mul_nonneg (sq_nonneg _) hh_nn) (le_of_lt hb0_pos)
          dsimp only [B]; linarith
      | treeOutStep i =>
        obtain ⟨v, rfl, rfl, _⟩ := harc
        obtain ⟨p_out, hp_out⟩ := hy₀_out
        rcases treeOut_exit_ord D cert hmst p_out hp_out with ⟨_, hEq, _⟩ | ⟨ox, hr1, hr2, hrv_ox⟩
        · cases hEq
        · have hox_in : AugMacroFreeReachable D cert hmst (.ord (P.inNativeState h_in)) (.ord ox) := by
            obtain ⟨q1, hq1⟩ := hy₀_r; obtain ⟨q2, hq2⟩ := hr1
            exact ⟨q1.append q2, (AugStateWalk.isMacroFree_append _ _).mpr ⟨hq1, hq2⟩⟩
          have hJox := hmid_J_le ox hox_in hr2
          have hrox_J := (J_sandwich D cert hmst (P.statePhys ox)).1
          have hw_le_rv : augArcLen D cert hmst (.treeOutStep (ownerParentPrunedEdge D cert hmst v.1 v.2)) ≤ D.r v.1 := by
            simp only [augArcLen, ownerParentPrunedEdge_w]
            exact (ownerParentEdge_spec D v.2).2.2.2.2.1
          have h16_nn : 0 ≤ (16 : ℝ) ^ 2 * (D.h : ℝ) * b0 :=
            mul_nonneg (mul_nonneg (sq_nonneg _) hh_nn) (le_of_lt hb0_pos)
          dsimp only [B]; linarith
      | ord k' =>
        obtain ⟨ox, oy, rfl, rfl, hk'⟩ := harc
        have hJx := hmid_J_le ox hx₀_r hx₀_out
        have hJy := hmid_J_le oy hy₀_r hy₀_out
        cases k' with
        | phaseSwitch => exact hB_nn
        | macroReset _ => simp [AugArcKind.isMacro, ArcKind.isMacro] at hnm
        | intrastate i =>
          have hrad_i : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
            have h1 := ((P.isNearRadial_iff i).mp hk'.1).1
            simp [isOuterRadial, P, outerRadialParams] at h1 ⊢; exact h1
          have hwi := surviving_radial_weight_le D cert hmst hrad_i
          have hsum : J D cert (G'.u i) + J D cert (G'.v i) =
              J D cert (P.statePhys ox) + J D cert (P.statePhys oy) := by
            rcases hk'.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2]; ring
          change G'.w i ≤ B; dsimp only [B]; linarith
        | nearTransfer i =>
          have hrad_i : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
            have h1 := ((P.isNearRadial_iff i).mp hk'.1).1
            simp [isOuterRadial, P, outerRadialParams] at h1 ⊢; exact h1
          have hwi := surviving_radial_weight_le D cert hmst hrad_i
          have hsum : J D cert (G'.u i) + J D cert (G'.v i) =
              J D cert (P.statePhys ox) + J D cert (P.statePhys oy) := by
            rcases hk'.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2]; ring
          change G'.w i ≤ B; dsimp only [B]; linarith
        | farTransfer i =>
          have hrad_i : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
            have h1 := ((P.isFarPosRadial_iff i).mp hk'.1).1
            simp [isOuterRadial, P, outerRadialParams] at h1 ⊢; exact h1
          have hwi := surviving_radial_weight_le D cert hmst hrad_i
          have hsum : J D cert (G'.u i) + J D cert (G'.v i) =
              J D cert (P.statePhys ox) + J D cert (P.statePhys oy) := by
            rcases hk'.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2]; ring
          change G'.w i ≤ B; dsimp only [B]; linarith
        | pivotRadial i =>
          have hrad_i : isOuterRadial D cert (outerPrunedOrigEdge D cert i) = true := by
            have h1 := ((P.isPivotRadial_iff i).mp hk'.1).1
            simp [isOuterRadial, P, outerRadialParams] at h1 ⊢; exact h1
          have hwi := surviving_radial_weight_le D cert hmst hrad_i
          have hsum : J D cert (G'.u i) + J D cert (G'.v i) =
              J D cert (P.statePhys ox) + J D cert (P.statePhys oy) := by
            rcases hk'.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2]; ring
          change G'.w i ≤ B; dsimp only [B]; linarith
  have hqin_max := hwalk_max_le q_in hmf_in ⟨.nil _, trivial⟩ ⟨q_out, hmf_out⟩
  have hqout_max := hwalk_max_le q_out hmf_out ⟨q_in, hmf_in⟩ ⟨.nil _, trivial⟩
  have hcoeff_ge1 : (1 : ℝ) ≤ 4 * (16 : ℝ) ^ 2 * (D.h : ℝ) := by
    have hh1 : (1 : ℝ) ≤ (D.h : ℝ) := by exact_mod_cast (by unfold OwnerDecomp.h; omega : 1 ≤ D.h)
    nlinarith
  have hwin : G'.w e_in ≤ B := by
    have : b0 ≤ B := by dsimp only [B]; nlinarith
    linarith
  have hwout : G'.w e_out ≤ B := by
    have : b0 ≤ B := by dsimp only [B]; nlinarith
    linarith
  have hI_le : augI_star D cert hmst z ≤ (B : WithTop ℝ) :=
    (augI_star_le_of_walk D cert hmst hm_in q_in hmf_in).trans
      (WithTop.coe_le_coe.mpr (max_le hwin hqin_max))
  have hO_le : augO_star D cert hmst z ≤ (B : WithTop ℝ) :=
    (augO_star_le_of_walk D cert hmst hm_out q_out hmf_out).trans
      (WithTop.coe_le_coe.mpr (max_le hwout hqout_max))
  have hmax : augTheta D cert hmst z ≤ (B : WithTop ℝ) := max_le hI_le hO_le
  rw [hth] at hmax
  exact ⟨hrz_le_th, hb0_le_th, WithTop.coe_le_coe.mp hmax⟩

end OuterBottleneck

end SSSP.Outer
