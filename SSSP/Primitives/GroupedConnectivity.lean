import Mathlib.Logic.Relation

/-! Independent component streams may share one reconstruction pass. Edges in
other groups cannot change a group's connectivity or its threshold semantics. -/
set_option autoImplicit false
namespace SSSP.Primitives
variable {α β : Type} {R S : α → α → Prop} (group : α → β)

 theorem eqvGen_preserves_group (stable : ∀u v,R u v → group u = group v)
    {u v : α} (h : Relation.EqvGen R u v) : group u = group v := by
  induction h with
  | rel a b hab => exact stable a b hab
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

 theorem eqvGen_restrict_group (stable : ∀u v,R u v → group u = group v)
    (g : β) {u v : α} (h : Relation.EqvGen R u v) :
    group u = g → Relation.EqvGen (fun a b => R a b ∧ group a = g) u v := by
  induction h with
  | rel a b hab => intro ha;exact Relation.EqvGen.rel a b ⟨hab,ha⟩
  | refl a => intro _;exact Relation.EqvGen.refl a
  | symm a b hab ih =>
      intro hb
      exact Relation.EqvGen.symm a b (ih ((eqvGen_preserves_group group stable hab).trans hb))
  | trans a b c hab hbc ih₁ ih₂ =>
      intro ha
      exact Relation.EqvGen.trans a b c (ih₁ ha)
        (ih₂ ((eqvGen_preserves_group group stable hab).symm.trans ha))

 theorem eqvGen_restrict_group_iff (stable : ∀u v,R u v → group u = group v)
    (g : β) {u v : α} (hu : group u = g) :
    Relation.EqvGen R u v ↔ Relation.EqvGen (fun a b => R a b ∧ group a = g) u v := by
  constructor
  · intro h;exact eqvGen_restrict_group group stable g h hu
  · intro h
    clear hu
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel a b hab.1
    | refl a => exact Relation.EqvGen.refl a
    | symm a b hab ih => exact Relation.EqvGen.symm a b ih
    | trans a b c hab hbc ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

/-- Threshold predicates may differ arbitrarily outside the queried group. -/
 theorem eqvGen_congr_in_group
    (stableR : ∀u v,R u v → group u = group v)
    (stableS : ∀u v,S u v → group u = group v)
    (g : β) (agree : ∀a b,group a = g → (R a b ↔ S a b))
    {u v : α} (hu : group u = g) : Relation.EqvGen R u v ↔ Relation.EqvGen S u v := by
  rw [eqvGen_restrict_group_iff group stableR g hu,
    eqvGen_restrict_group_iff group stableS g hu]
  have hrel : (fun a b => R a b ∧ group a = g) = (fun a b => S a b ∧ group a = g) := by
    funext a b
    apply propext
    constructor
    · intro h;exact ⟨(agree a b h.2).mp h.1,h.2⟩
    · intro h;exact ⟨(agree a b h.2).mpr h.1,h.2⟩
  rw [hrel]

end SSSP.Primitives
