import SSSP.Primitives.ParentMergeLCA

/-! LCA transport for a forest reparented to nearest retained ancestors.
The retained flags and nearest table are computed by separate actual passes. -/
set_option autoImplicit false
namespace SSSP.Primitives

 theorem RootedForest.lca_nearestKept {k : ℕ} (raw rewired : RootedForest k)
    (keep : Fin k → Bool) (nearest : Fin k → Option (Fin k))
    (hancestor : ∀a u,keep u=true →
      (rewired.IsAncestor a u ↔ raw.IsAncestor a u ∧ keep a=true))
    (hsome : ∀v a,nearest v=some a → keep a=true ∧ raw.IsAncestor a v ∧
      ∀b,keep b=true → raw.IsAncestor b v → raw.IsAncestor b a)
    (hnone : ∀v,nearest v=none → ∀a,keep a=true → ¬raw.IsAncestor a v)
    (u v : Fin k) (hu : keep u=true) (hv : keep v=true) :
    rewired.lca u v=(raw.lca u v).bind nearest := by
  have hno : (∀a,¬(rewired.IsAncestor a u ∧ rewired.IsAncestor a v)) → rewired.lca u v=none := by
    intro h
    by_contra hne
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hne
    exact h a (rewired.lca_is_common_ancestor ha)
  cases hr : raw.lca u v with
  | none =>
    change rewired.lca u v=none
    apply hno
    rintro a ⟨hau,hav⟩
    have haU := ((hancestor a u hu).mp hau).1
    have haV := ((hancestor a v hv).mp hav).1
    have hs : raw.sameComponent u v :=
      (raw.rootOf_eq_of_isAncestor haU).trans (raw.rootOf_eq_of_isAncestor haV).symm
    exact (raw.lca_eq_none_iff u v).mp hr hs
  | some r =>
    change rewired.lca u v=nearest r
    cases hn : nearest r with
    | none =>
      change rewired.lca u v=none
      apply hno
      rintro a ⟨hau,hav⟩
      obtain ⟨haU,hkeep⟩ := (hancestor a u hu).mp hau
      have haV := ((hancestor a v hv).mp hav).1
      exact hnone r hn a hkeep (raw.lca_isAncestor_of_common hr haU haV)
    | some a =>
      change rewired.lca u v=some a
      obtain ⟨ha,har,hleast⟩ := hsome r a hn
      obtain ⟨hru,hrv⟩ := raw.lca_is_common_ancestor hr
      apply rewired.lca_eq_some_of_candidate u v a
        ((hancestor a u hu).mpr ⟨raw.isAncestor_trans har hru,ha⟩)
        ((hancestor a v hv).mpr ⟨raw.isAncestor_trans har hrv,ha⟩)
      intro b hbu hbv
      obtain ⟨hbU,hb⟩ := (hancestor b u hu).mp hbu
      have hbV := ((hancestor b v hv).mp hbv).1
      exact (hancestor b a ha).mpr ⟨hleast b hb (raw.lca_isAncestor_of_common hr hbU hbV),hb⟩

end SSSP.Primitives
