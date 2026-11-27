import Mathlib.Logic.Relation

/-! Lift a contracted edge path when every incident fiber is active. This is
pure graph correctness: no runtime representative or path is selected. -/
set_option autoImplicit false
namespace SSSP.Primitives

 theorem active_projection_lift {X Y : Type} (project : X → Y) (active : X → Prop)
    (R : X → X → Prop) (E : Y → Y → Prop)
    (symmetric : ∀a b,R a b → R b a)
    (fiber : ∀a b,active a → project a=project b → active b ∧ Relation.ReflTransGen R a b)
    (edge : ∀u v,E u v → ∃a b,project a=u ∧ project b=v ∧ active a ∧ active b ∧ R a b)
    {u v : X} (hne : project u≠project v) (path : Relation.EqvGen E (project u) (project v)) :
    active u ∧ active v ∧ Relation.ReflTransGen R u v := by
  have path_symm : ∀a b,Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih => exact Relation.ReflTransGen.head (symmetric _ _ hbc) ih
  let L : Y → Y → Prop := fun x y => x=y ∨
    ∃a b,project a=x ∧ project b=y ∧ active a ∧ active b ∧ Relation.ReflTransGen R a b
  have closed : ∀x y,Relation.EqvGen E x y → L x y := by
    intro x y h
    induction h with
    | rel x y hxy =>
      obtain ⟨a,b,ha,hb,haa,hba,hab⟩ := edge x y hxy
      exact Or.inr ⟨a,b,ha,hb,haa,hba,Relation.ReflTransGen.single hab⟩
    | refl x => exact Or.inl rfl
    | symm x y hxy ih =>
      rcases ih with h|⟨a,b,ha,hb,haa,hba,hab⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨b,a,hb,ha,hba,haa,path_symm _ _ hab⟩
    | trans x y z hxy hyz ih₁ ih₂ =>
      rcases ih₁ with h|⟨a,b,ha,hb,haa,hba,hab⟩
      · subst y
        exact ih₂
      · rcases ih₂ with h|⟨c,d,hc,hd,hca,hda,hcd⟩
        · subst z
          exact Or.inr ⟨a,b,ha,hb,haa,hba,hab⟩
        · have hbc := (fiber b c hba (hb.trans hc.symm)).2
          exact Or.inr ⟨a,d,ha,hd,haa,hda,hab.trans (hbc.trans hcd)⟩
  rcases closed _ _ path with h|⟨a,b,ha,hb,haa,hba,hab⟩
  · exact False.elim (hne h)
  · have hau := fiber a u haa ha
    have hbv := fiber b v hba hb
    exact ⟨hau.1,hbv.1,(path_symm _ _ hau.2).trans (hab.trans hbv.2)⟩

end SSSP.Primitives
