import SSSP.Primitives.SearchSelect

/-! A graph whose vertices are disjoint strong-connectivity classes is acyclic.
The relation and membership maps are certificates only; graph edges are retained. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace Digraph
variable {α : Type} (G : Digraph) (reach : α → α → Prop)
  (trans : ∀a b c,reach a b → reach b c → reach a c)
  (member : Fin G.k → α → Prop)
  (inside : ∀u x y,member u x → member u y → reach x y)
  (edge : ∀u v,v∈G.adj u → u≠v ∧ ∃x y,member u x ∧ member v y ∧ reach x y)

include trans inside edge

 theorem Walk.lift_partition {u v : Fin G.k} (walk : G.Walk u v)
    (x y : α) (hx : member u x) (hy : member v y) : reach x y := by
  induction walk generalizing x y with
  | nil u=>exact inside u x y hx hy
  | @cons u v w he rest ih=>
    obtain ⟨hne,a,b,ha,hb,hab⟩ := edge u v he
    exact trans x a y (inside u x a hx ha) (trans a b y hab (ih b y hb hy))

 theorem isDAG_of_scc_partition
    (separate : ∀u v,u≠v → ∀x y,member u x → member v y → ¬(reach x y ∧ reach y x)) :
    G.IsDAG := by
  intro u walk
  cases walk with
  | nil=>rfl
  | @cons u v w he rest=>
    obtain ⟨hne,x,y,hx,hy,hxy⟩ := edge u v he
    have hyx := rest.lift_partition G reach trans member inside edge y x hy hx
    exact False.elim (separate u v hne x y hx hy ⟨hxy,hyx⟩)

end Digraph
end SSSP.Primitives
