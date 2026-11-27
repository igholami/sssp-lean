import Mathlib.Logic.Relation

/-! Transport relation paths inside one invariant group. -/
set_option autoImplicit false
namespace SSSP.Primitives

 theorem eqvGen_group_preserves {α β : Type} (group : α→β) {R : α→α→Prop}
    (stable : ∀a b,R a b →group a=group b) {u v : α} (h : Relation.EqvGen R u v) : group u=group v := by
  induction h with
  | rel a b hab =>exact stable a b hab
  | refl a =>rfl
  | symm a b hab ih =>exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ =>exact ih₁.trans ih₂

 theorem eqvGen_transport_group {α β : Type} (group : α→β) (B : β)
    {R S : α→α→Prop} (stable : ∀a b,R a b →group a=group b)
    (lift : ∀a b,R a b →group a=B →S a b)
    {u v : α} (h : Relation.EqvGen R u v) (hu : group u=B) : Relation.EqvGen S u v := by
  have transfer : ∀a b,Relation.EqvGen R a b →group a=B →Relation.EqvGen S a b := by
    intro a b path
    induction path with
    | rel a b hab =>intro ha;exact .rel a b (lift a b hab ha)
    | refl a =>intro _;exact .refl a
    | symm a b hab ih =>
      intro hb
      have ha := (eqvGen_group_preserves group stable hab).trans hb
      exact .symm a b (ih ha)
    | trans a b c hab hbc ih₁ ih₂ =>
      intro ha
      have hb := (eqvGen_group_preserves group stable hab).symm.trans ha
      exact .trans a b c (ih₁ ha) (ih₂ hb)
  exact transfer u v h hu

end SSSP.Primitives
