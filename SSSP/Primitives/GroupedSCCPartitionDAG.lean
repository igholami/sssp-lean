import SSSP.Primitives.SCCPartitionDAG

/-! Independent SCC quotients may share one stored graph when every edge stays
inside its unique parent group. -/
set_option autoImplicit false
namespace SSSP.Primitives.Digraph
open scoped Classical

 theorem isDAG_of_grouped_scc_partition {α β : Type} (G : Digraph)
    (group : Fin G.k → β) (reach : β → α → α → Prop)
    (trans : ∀g x y z,reach g x y → reach g y z → reach g x z)
    (member : Fin G.k → α → Prop)
    (inside : ∀u x y,member u x → member u y → reach (group u) x y)
    (separate : ∀u v,u≠v → group u=group v → ∀x y,member u x → member v y →
      ¬(reach (group u) x y ∧ reach (group u) y x))
    (edge : ∀u v,v∈G.adj u → u≠v ∧ group u=group v ∧
      ∃x y,member u x ∧ member v y ∧ reach (group u) x y) : G.IsDAG := by
  let liftedReach : (β×α) → (β×α) → Prop := fun x y=>x.1=y.1 ∧ reach x.1 x.2 y.2
  let liftedMember : Fin G.k → β×α → Prop := fun u x=>x.1=group u ∧ member u x.2
  have htrans : ∀a b c,liftedReach a b → liftedReach b c → liftedReach a c := by
    rintro ⟨g,x⟩ ⟨h,y⟩ ⟨i,z⟩ ⟨hgh,hxy⟩ ⟨hhi,hyz⟩
    dsimp only at *
    subst h
    subst i
    exact ⟨rfl,trans g x y z hxy hyz⟩
  have hinside : ∀u x y,liftedMember u x → liftedMember u y → liftedReach x y := by
    rintro u ⟨g,x⟩ ⟨h,y⟩ ⟨hgu,hx⟩ ⟨hhu,hy⟩
    dsimp only at *
    subst g
    subst h
    exact ⟨rfl,inside u x y hx hy⟩
  have hedge : ∀u v,v∈G.adj u → u≠v ∧ ∃x y,liftedMember u x ∧ liftedMember v y ∧ liftedReach x y := by
    intro u v he
    obtain ⟨hne,hgroup,x,y,hx,hy,hxy⟩ := edge u v he
    exact ⟨hne,(group u,x),(group v,y),⟨rfl,hx⟩,⟨rfl,hy⟩,hgroup,hxy⟩
  have hseparate : ∀u v,u≠v → ∀x y,liftedMember u x → liftedMember v y → ¬(liftedReach x y ∧ liftedReach y x) := by
    rintro u v hne ⟨g,x⟩ ⟨h,y⟩ ⟨hgu,hx⟩ ⟨hhv,hy⟩ ⟨⟨hgh,hxy⟩,⟨hhg,hyx⟩⟩
    dsimp only at *
    subst g
    subst h
    exact separate u v hne hgh x y hx hy ⟨hxy,by simpa only [hgh] using hyx⟩
  exact isDAG_of_scc_partition G liftedReach htrans liftedMember hinside hedge hseparate
end SSSP.Primitives.Digraph
