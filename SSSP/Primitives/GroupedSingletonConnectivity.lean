import SSSP.Primitives.GroupedConnectivity
set_option autoImplicit false
namespace SSSP.Primitives

theorem eqvGen_eq_of_group_no_edges {α β : Type} {R : α→α→Prop}
    (group : α→β) (stable : ∀a b,R a b → group a=group b)
    (u v : α) (isolated : ∀a b,group a=group u → ¬R a b)
    (path : Relation.EqvGen R u v) : u=v := by
  have h := eqvGen_restrict_group group stable (group u) path rfl
  have all_eq : ∀a b,Relation.EqvGen (fun a b => R a b ∧ group a=group u) a b → a=b := by
    intro a b hp
    induction hp with
    | rel a b hab => exact False.elim (isolated a b hab.2 hab.1)
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  exact all_eq u v h

end SSSP.Primitives
