import SSSP.Primitives.TreeForest

set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

def ParentReach {α : Type} (parent : α → Option α) (u v : α) : Prop :=
  Relation.ReflTransGen (fun a b => parent a = some b) u v

noncomputable def mergeParents {α : Type} (parent : α → Option α) (left right fresh : α) :
    α → Option α :=
  Function.update (Function.update parent left (some fresh)) right (some fresh)

theorem mergeParents_preserves {α : Type} (parent : α → Option α)
    (left right fresh : α) (hl : parent left = none) (hr : parent right = none)
    {u v : α} (h : ParentReach parent u v) :
    ParentReach (mergeParents parent left right fresh) u v := by
  apply Relation.ReflTransGen.mono (p := fun a b => mergeParents parent left right fresh a = some b) ?_ u v h
  intro a b hab
  have hal : a ≠ left := by intro he; subst a; rw [hl] at hab; contradiction
  have har : a ≠ right := by intro he; subst a; rw [hr] at hab; contradiction
  simpa only [mergeParents,Function.update_of_ne har,Function.update_of_ne hal] using hab

/-- The only new ancestor after joining two roots is the newly allocated root.
This is a statement about the actual updated parent array. -/
theorem mergeParents_reach_iff {α : Type} (parent : α → Option α)
    (left right fresh : α) (hl : parent left = none) (hr : parent right = none)
    (hz : parent fresh = none) (hfl : fresh ≠ left) (hfr : fresh ≠ right)
    (u v : α) :
    ParentReach (mergeParents parent left right fresh) u v ↔
      ParentReach parent u v ∨
        ((ParentReach parent u left ∨ ParentReach parent u right) ∧ v = fresh) := by
  have hnewz : mergeParents parent left right fresh fresh = none := by
    simp only [mergeParents,Function.update_of_ne hfr,Function.update_of_ne hfl,hz]
  have hnewl : mergeParents parent left right fresh left = some fresh := by
    by_cases he : left = right
    · subst right; simp [mergeParents]
    · simp only [mergeParents,Function.update_of_ne he,Function.update_self]
  have hnewr : mergeParents parent left right fresh right = some fresh := by
    simp only [mergeParents,Function.update_self]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail a b hab hstep ih =>
      rcases ih with hold | ⟨hjoin,rfl⟩
      · by_cases hal : a = left
        · subst a
          have hb : b = fresh := Option.some.inj (hstep.symm.trans hnewl)
          exact Or.inr ⟨Or.inl hold,hb⟩
        · by_cases har : a = right
          · subst a
            have hb : b = fresh := Option.some.inj (hstep.symm.trans hnewr)
            exact Or.inr ⟨Or.inr hold,hb⟩
          · have hs : parent a = some b := by
              simpa only [mergeParents,Function.update_of_ne har,Function.update_of_ne hal] using hstep
            exact Or.inl (.tail hold hs)
      · rw [hnewz] at hstep
        contradiction
  · rintro (hold | ⟨hjoin,hv⟩)
    · exact mergeParents_preserves parent left right fresh hl hr hold
    · rw [hv]
      rcases hjoin with hleft | hright
      · exact .tail (mergeParents_preserves parent left right fresh hl hr hleft) hnewl
      · exact .tail (mergeParents_preserves parent left right fresh hl hr hright) hnewr

theorem RootedForest.parentReach_iff {n : ℕ} (F : RootedForest n) (u v : Fin n) :
    ParentReach F.parent u v ↔ F.IsAncestor v u := by
  constructor
  · intro h
    induction h with
    | refl => exact F.isAncestor_refl u
    | tail hab hstep ih => exact F.isAncestor_trans (F.isAncestor_parent hstep) ih
  · intro h
    obtain ⟨t,htbound,ht⟩ := (F.isAncestor_iff_ancestorUp v u).mp h
    rw [← ht]
    clear h ht v htbound
    induction t generalizing u with
    | zero => exact .refl
    | succ t ih =>
      cases hp : F.parent u with
      | none => rw [F.ancestorUp_root hp]; exact .refl
      | some p =>
        rw [F.ancestorUp_parent hp]
        exact (show ParentReach F.parent u p from Relation.ReflTransGen.single hp).trans (ih p)

theorem parentReach_eq_of_no_incoming {α : Type} (parent : α → Option α) (fresh u : α)
    (hno : ∀ v, parent v ≠ some fresh) (h : ParentReach parent u fresh) : u = fresh := by
  cases h with
  | refl => rfl
  | tail _ hlast => exact False.elim (hno _ hlast)

theorem parentReach_val_le {k : ℕ} (parent : Fin k → Option (Fin k))
    (hp : ∀ u v, parent u = some v → u.val < v.val)
    {u v : Fin k} (h : ParentReach parent u v) : u.val ≤ v.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hlast ih => exact ih.trans (hp _ _ hlast).le

end SSSP.Primitives
