import Mathlib.Logic.Relation

/-! A group with no incident relation edge consists of singleton equivalence
classes, even when other groups contain arbitrary edges. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

 theorem eqvGen_isolated_group {α β : Type} (group : α→β) (B : β) (R : α→α→Prop)
    (stable : ∀a b,R a b →group a=group b)
    (absent : ∀a b,R a b →group a≠B)
    {u v : α} (hu : group u=B) (path : Relation.EqvGen R u v) : u=v := by
  classical
  let tag : α→Option α := fun x =>if group x=B then some x else none
  have hedge : ∀a b,R a b →tag a=tag b := by
    intro a b hab
    have ha := absent a b hab
    have hb : group b≠B := by rw [←stable a b hab];exact ha
    simp only [tag,ha,hb,ite_false]
  have hlabel : ∀a b,Relation.EqvGen R a b →tag a=tag b := by
    intro a b hp
    induction hp with
    | rel a b hab =>exact hedge a b hab
    | refl a =>rfl
    | symm a b hab ih =>exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ =>exact ih₁.trans ih₂
  have ht := hlabel u v path
  by_cases hv : group v=B
  · simpa only [tag,hu,hv,ite_true,Option.some.injEq] using ht
  · simp only [tag,hu,hv,ite_true,ite_false,reduceCtorEq] at ht

end SSSP.Primitives
