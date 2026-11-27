import SSSP.Primitives.ParentMergeReachability

set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

theorem RootedForest.rootOf_root {n : ℕ} (F : RootedForest n) (r : Fin n)
    (hr : F.parent r = none) : F.rootOf r = r := by
  have hd := F.depth_root r hr
  change F.ancestorAt r 0 = r
  rw [← hd,F.ancestorAt_depth]

theorem RootedForest.lca_eq_some_of_candidate {n : ℕ} (F : RootedForest n)
    (u v w : Fin n) (hwu : F.IsAncestor w u) (hwv : F.IsAncestor w v)
    (hleast : ∀ a, F.IsAncestor a u → F.IsAncestor a v → F.IsAncestor a w) :
    F.lca u v = some w := by
  have hcomp : F.sameComponent u v := by
    change F.rootOf u = F.rootOf v
    exact (F.rootOf_eq_of_isAncestor hwu).trans (F.rootOf_eq_of_isAncestor hwv).symm
  have hne : F.lca u v ≠ none := by
    intro hn
    exact (F.lca_eq_none_iff u v).mp hn hcomp
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨hzu,hzv⟩ := F.lca_is_common_ancestor hz
  have hzw := hleast z hzu hzv
  have hwz := F.lca_isAncestor_of_common hz hwu hwv
  have he : z = w := F.isAncestor_antisymm hzw hwz
  simpa only [he] using hz

theorem RootedForest.merge_ancestor_iff {n : ℕ} (F F' : RootedForest n)
    (left right fresh : Fin n)
    (he : F'.parent = mergeParents F.parent left right fresh)
    (hl : F.parent left = none) (hr : F.parent right = none)
    (hz : F.parent fresh = none) (hfl : fresh ≠ left) (hfr : fresh ≠ right)
    (a u : Fin n) :
    F'.IsAncestor a u ↔ F.IsAncestor a u ∨
      ((F.IsAncestor left u ∨ F.IsAncestor right u) ∧ a = fresh) := by
  rw [← F'.parentReach_iff,he,mergeParents_reach_iff F.parent left right fresh hl hr hz hfl hfr,
    F.parentReach_iff,F.parentReach_iff,F.parentReach_iff]

theorem RootedForest.lca_of_parent_eq {n : ℕ} (F F' : RootedForest n)
    (he : F'.parent = F.parent) (u v : Fin n) : F'.lca u v = F.lca u v := by
  have ha : ∀ a b, F'.IsAncestor a b ↔ F.IsAncestor a b := by
    intro a b
    rw [← F'.parentReach_iff,he,F.parentReach_iff]
  cases hh : F.lca u v with
  | none =>
    by_contra hne
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hwu,hwv⟩ := F'.lca_is_common_ancestor hw
    have hc : F.sameComponent u v := by
      exact (F.rootOf_eq_of_isAncestor ((ha w u).mp hwu)).trans
        (F.rootOf_eq_of_isAncestor ((ha w v).mp hwv)).symm
    exact (F.lca_eq_none_iff u v).mp hh hc
  | some w =>
    obtain ⟨hwu,hwv⟩ := F.lca_is_common_ancestor hh
    apply F'.lca_eq_some_of_candidate u v w ((ha w u).mpr hwu) ((ha w v).mpr hwv)
    intro a hau hav
    exact (ha a w).mpr (F.lca_isAncestor_of_common hh ((ha a u).mp hau) ((ha a v).mp hav))

/-- Joining roots preserves every LCA already defined before the join. -/
theorem RootedForest.merge_lca_preserved {n : ℕ} (F F' : RootedForest n)
    (left right fresh : Fin n)
    (he : F'.parent = mergeParents F.parent left right fresh)
    (hl : F.parent left = none) (hr : F.parent right = none)
    (hz : F.parent fresh = none) (hfl : fresh ≠ left) (hfr : fresh ≠ right)
    (u v w : Fin n) (hw : F.lca u v = some w) : F'.lca u v = some w := by
  have ha := F.merge_ancestor_iff F' left right fresh he hl hr hz hfl hfr
  have hnewroot : F'.parent fresh = none := by
    rw [he]
    simp [mergeParents,Function.update_apply,hfr,hfl,hz]
  obtain ⟨hwu,hwv⟩ := F.lca_is_common_ancestor hw
  have hwu' := (ha w u).mpr (Or.inl hwu)
  have hwv' := (ha w v).mpr (Or.inl hwv)
  apply F'.lca_eq_some_of_candidate u v w hwu' hwv'
  intro a hau hav
  rcases (ha a u).mp hau with hauOld | ⟨_,haeq⟩
  · rcases (ha a v).mp hav with havOld | ⟨_,haeq⟩
    · exact (ha a w).mpr (Or.inl (F.lca_isAncestor_of_common hw hauOld havOld))
    · subst a
      have huRoot : F'.rootOf u = fresh :=
        (F'.rootOf_eq_of_isAncestor hau).trans (F'.rootOf_root fresh hnewroot)
      have hwRoot : F'.rootOf w = fresh :=
        (F'.rootOf_eq_of_isAncestor hwu').symm.trans huRoot
      rw [← hwRoot]
      exact F'.isAncestor_rootOf w
  · subst a
    have huRoot : F'.rootOf u = fresh :=
      (F'.rootOf_eq_of_isAncestor hau).trans (F'.rootOf_root fresh hnewroot)
    have hwRoot : F'.rootOf w = fresh :=
      (F'.rootOf_eq_of_isAncestor hwu').symm.trans huRoot
    rw [← hwRoot]
    exact F'.isAncestor_rootOf w

/-- Vertices in the two formerly distinct trees obtain exactly the newly
allocated merge node as their LCA. -/
theorem RootedForest.merge_lca_cross {n : ℕ} (F F' : RootedForest n)
    (left right fresh : Fin n)
    (he : F'.parent = mergeParents F.parent left right fresh)
    (hl : F.parent left = none) (hr : F.parent right = none)
    (hz : F.parent fresh = none) (hfl : fresh ≠ left) (hfr : fresh ≠ right)
    (hlr : left ≠ right) (u v : Fin n)
    (hlu : F.IsAncestor left u) (hrv : F.IsAncestor right v) :
    F'.lca u v = some fresh := by
  have ha := F.merge_ancestor_iff F' left right fresh he hl hr hz hfl hfr
  have hfu := (ha fresh u).mpr (Or.inr ⟨Or.inl hlu,rfl⟩)
  have hfv := (ha fresh v).mpr (Or.inr ⟨Or.inr hrv,rfl⟩)
  apply F'.lca_eq_some_of_candidate u v fresh hfu hfv
  intro a hau hav
  rcases (ha a u).mp hau with hauOld | ⟨_,haeq⟩
  · rcases (ha a v).mp hav with havOld | ⟨_,haeq⟩
    · have huRoot : F.rootOf u = left :=
        (F.rootOf_eq_of_isAncestor hlu).trans (F.rootOf_root left hl)
      have hvRoot : F.rootOf v = right :=
        (F.rootOf_eq_of_isAncestor hrv).trans (F.rootOf_root right hr)
      have hsame := (F.rootOf_eq_of_isAncestor hauOld).trans
        (F.rootOf_eq_of_isAncestor havOld).symm
      exact False.elim (hlr (huRoot.symm.trans (hsame.trans hvRoot)))
    · subst a; exact F'.isAncestor_refl fresh
  · subst a; exact F'.isAncestor_refl fresh

end SSSP.Primitives
