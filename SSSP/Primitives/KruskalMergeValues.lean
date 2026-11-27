import SSSP.Primitives.KruskalMergeInvariant

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem kruskalMergeStep_parent_join {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (he : (findMergeRepresentatives s.components x y).val.left ≠
      (findMergeRepresentatives s.components x y).val.right) :
    (kruskalMergeStep s x y fresh weight).val.parent =
      mergeParents s.parent
        (s.componentNode (findMergeRepresentatives s.components x y).val.left)
        (s.componentNode (findMergeRepresentatives s.components x y).val.right) fresh := by
  rw [kruskalMergeStep_val]
  dsimp only
  rw [if_neg he]
  funext z
  simp only [mergeParents,Function.update_apply]
  split_ifs <;> rfl

theorem KruskalComponentInv.lca_ne_fresh {n k : ℕ} {leaf : Fin n → Fin k}
    {s : KruskalMergeState n k} (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (fresh : Fin k) (hb : KruskalAllocatedBelow s fresh.val)
    (F : RootedForest k) (hF : F.parent = s.parent)
    (u v : Fin n) (w : Fin k) (hw : F.lca (leaf u) (leaf v) = some w) : w ≠ fresh := by
  have hlt : (leaf u).val < fresh.val :=
    lt_of_le_of_lt (parentReach_val_le s.parent hp (h.reaches u)) (hb.1 _)
  have hno : ∀ z, s.parent z ≠ some fresh := by
    intro z hz
    have hh := hb.2 z fresh hz
    omega
  intro he
  subst w
  have ha := (F.lca_is_common_ancestor hw).1
  have hr : ParentReach s.parent (leaf u) fresh := by
    rw [← hF]
    exact (F.parentReach_iff _ _).mpr ha
  have hh := congrArg Fin.val (parentReach_eq_of_no_incoming s.parent fresh (leaf u) hno hr)
  omega

/-- A previously connected pair retains both its exact reconstruction LCA and
its stored height through the actual next merge. -/
theorem kruskalMergeStep_preserves_value {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : KruskalAllocatedBelow s fresh.val)
    (F F' : RootedForest k) (hF : F.parent = s.parent)
    (hF' : F'.parent = (kruskalMergeStep s x y fresh weight).val.parent)
    (u v : Fin n) (w : Fin k) (hw : F.lca (leaf u) (leaf v) = some w) :
    F'.lca (leaf u) (leaf v) = some w ∧
      (kruskalMergeStep s x y fresh weight).val.height w = s.height w := by
  let out := (findMergeRepresentatives s.components x y).val
  have ho := findMergeRepresentatives_components s.components h.valid x y
  have hwf := h.lca_ne_fresh hp fresh hb F hF u v w hw
  by_cases he : out.left = out.right
  · have hparent : (kruskalMergeStep s x y fresh weight).val.parent = s.parent := by
      rw [kruskalMergeStep_val]
      change (if out.left = out.right then {s with components := out.state} else _).parent = s.parent
      rw [if_pos he]
    have hh := F.lca_of_parent_eq F' (hF'.trans (hparent.trans hF.symm)) (leaf u) (leaf v)
    refine ⟨hh.trans hw,?_⟩
    rw [kruskalMergeStep_val]
    change (if out.left = out.right then {s with components := out.state} else _).height w = s.height w
    rw [if_pos he]
  · have hz : s.parent fresh = none := by
      cases hz : s.parent fresh with
      | none => rfl
      | some p => have h1 := hp fresh p hz; have h2 := hb.2 fresh p hz; omega
    have hleft : F.parent (s.componentNode out.left) = none := by
      rw [hF,show out.left = rootOf s.components x from ho.1]
      exact h.terminal x
    have hright : F.parent (s.componentNode out.right) = none := by
      rw [hF,show out.right = rootOf s.components y from ho.2.1]
      exact h.terminal y
    have hfl : fresh ≠ s.componentNode out.left := by
      intro hh
      have hv := congrArg Fin.val hh
      have hlt := hb.1 out.left
      omega
    have hfr : fresh ≠ s.componentNode out.right := by
      intro hh
      have hv := congrArg Fin.val hh
      have hlt := hb.1 out.right
      omega
    have hparent : F'.parent = mergeParents F.parent (s.componentNode out.left)
        (s.componentNode out.right) fresh := by
      rw [hF',kruskalMergeStep_parent_join s x y fresh weight he,hF]
    have hnew := F.merge_lca_preserved F' (s.componentNode out.left) (s.componentNode out.right)
      fresh hparent hleft hright (by rw [hF]; exact hz) hfl hfr (leaf u) (leaf v) w hw
    refine ⟨hnew,?_⟩
    rw [kruskalMergeStep_val]
    dsimp only
    rw [if_neg he]
    exact Function.update_of_ne hwf _ _

/-- A newly connected pair receives precisely the copied current edgeweight,
not an uncharged semantic bottleneck lookup. -/
theorem kruskalMergeStep_cross_value {n k : ℕ} {leaf : Fin n → Fin k}
    (s : KruskalMergeState n k) (h : KruskalComponentInv leaf s)
    (hp : MergeParentsIncreasing s) (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hb : KruskalAllocatedBelow s fresh.val)
    (F F' : RootedForest k) (hF : F.parent = s.parent)
    (hF' : F'.parent = (kruskalMergeStep s x y fresh weight).val.parent)
    (u v : Fin n) (hux : rootOf s.components u = rootOf s.components x)
    (hvy : rootOf s.components v = rootOf s.components y)
    (hxy : rootOf s.components x ≠ rootOf s.components y) :
    F'.lca (leaf u) (leaf v) = some fresh ∧
      (kruskalMergeStep s x y fresh weight).val.height fresh = weight := by
  let out := (findMergeRepresentatives s.components x y).val
  have ho := findMergeRepresentatives_components s.components h.valid x y
  have he : out.left ≠ out.right := by
    intro hh
    exact hxy (ho.1.symm.trans (hh.trans ho.2.1))
  have hz : s.parent fresh = none := by
    cases hz : s.parent fresh with
    | none => rfl
    | some p => have h1 := hp fresh p hz; have h2 := hb.2 fresh p hz; omega
  have hleft : F.parent (s.componentNode out.left) = none := by
    rw [hF,show out.left = rootOf s.components x from ho.1]
    exact h.terminal x
  have hright : F.parent (s.componentNode out.right) = none := by
    rw [hF,show out.right = rootOf s.components y from ho.2.1]
    exact h.terminal y
  have hfl : fresh ≠ s.componentNode out.left := by
    intro hh
    have hv := congrArg Fin.val hh
    have hlt := hb.1 out.left
    omega
  have hfr : fresh ≠ s.componentNode out.right := by
    intro hh
    have hv := congrArg Fin.val hh
    have hlt := hb.1 out.right
    omega
  have hparent : F'.parent = mergeParents F.parent (s.componentNode out.left)
      (s.componentNode out.right) fresh := by
    rw [hF',kruskalMergeStep_parent_join s x y fresh weight he,hF]
  have hlr : s.componentNode out.left ≠ s.componentNode out.right := by
    intro hh
    apply hxy
    apply (h.distinct x y).mp
    simpa only [show out.left = rootOf s.components x from ho.1,
      show out.right = rootOf s.components y from ho.2.1] using hh
  have hlu : F.IsAncestor (s.componentNode out.left) (leaf u) := by
    apply (F.parentReach_iff _ _).mp
    rw [hF,show out.left = rootOf s.components x from ho.1,← hux]
    exact h.reaches u
  have hrv : F.IsAncestor (s.componentNode out.right) (leaf v) := by
    apply (F.parentReach_iff _ _).mp
    rw [hF,show out.right = rootOf s.components y from ho.2.1,← hvy]
    exact h.reaches v
  have hc := F.merge_lca_cross F' (s.componentNode out.left) (s.componentNode out.right)
    fresh hparent hleft hright (by rw [hF]; exact hz) hfl hfr hlr (leaf u) (leaf v) hlu hrv
  refine ⟨hc,?_⟩
  rw [kruskalMergeStep_val]
  dsimp only
  rw [if_neg he]
  exact Function.update_self _ _ _

end SSSP.Primitives
