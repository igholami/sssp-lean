import SSSP.Model.Graph
import SSSP.Model.CostModel
import SSSP.Local.OwnerDecomposition
import Mathlib.Tactic

/-! Mathematical zero-component relations and the contraction result interface. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
section ZeroContraction
variable (G : Multigraph)

/-- Zero-edge adjacency relation in `G`. -/
def ZeroStep (x y : Fin G.n) : Prop :=
  ∃ e : Fin G.m, G.EdgeStep x y e ∧ G.w e = 0

/-- Two vertices lie in the same zero-weight connected component. -/
def SameZeroComp (x y : Fin G.n) : Prop :=
  Relation.ReflTransGen (ZeroStep G) x y

theorem sameZeroComp_refl (x : Fin G.n) : SameZeroComp G x x :=
  Relation.ReflTransGen.refl

theorem sameZeroComp_symm {x y : Fin G.n} (h : SameZeroComp G x y) : SameZeroComp G y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hw⟩ := hstep
    exact Relation.ReflTransGen.head ⟨e, G.edgeStep_symm he, hw⟩ ih

theorem sameZeroComp_trans {x y z : Fin G.n}
    (h1 : SameZeroComp G x y) (h2 : SameZeroComp G y z) : SameZeroComp G x z :=
  Relation.ReflTransGen.trans h1 h2

/-- A zero-component relation yields a zero-length walk in `G`. -/
theorem exists_zero_walk_of_sameZeroComp {x y : Fin G.n} (h : SameZeroComp G x y) :
    ∃ p : G.Walk x y, p.len = 0 := by
  induction h with
  | refl => exact ⟨.nil x, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨e, he, hw⟩ := hstep
    refine ⟨p.append (.cons e he (.nil _)), ?_⟩
    rw [p.len_append, hp]; simp [Multigraph.Walk.len, hw]

theorem dist_eq_of_sameZeroComp (s : Fin G.n) {x y : Fin G.n} (h : SameZeroComp G x y) :
    G.dist s x = G.dist s y := by
  obtain ⟨p1, hp1⟩ := exists_zero_walk_of_sameZeroComp G h
  obtain ⟨p2, hp2⟩ := exists_zero_walk_of_sameZeroComp G (sameZeroComp_symm G h)
  have hd1 : G.dist x y ≤ (0 : ℝ) := by rw [← hp1]; exact G.dist_le_walk p1
  have hd2 : G.dist y x ≤ (0 : ℝ) := by rw [← hp2]; exact G.dist_le_walk p2
  apply le_antisymm
  · calc G.dist s x ≤ G.dist s y + G.dist y x := G.dist_triangle s y x
      _ ≤ G.dist s y + (0 : ℝ) := add_le_add_right hd2 _
      _ = G.dist s y := by simp
  · calc G.dist s y ≤ G.dist s x + G.dist x y := G.dist_triangle s x y
      _ ≤ G.dist s x + (0 : ℝ) := add_le_add_right hd1 _
      _ = G.dist s x := by simp

/-- Result of contracting zero-edge components and restricting to the source's
reachable component (Step 1 of Algorithm 7). -/
structure ZeroContracted (G : Multigraph) (s : Fin G.n) where
  Gc : PosGraph
  sc : Fin Gc.n
  n_le : Gc.n ≤ G.n
  m_le : Gc.m ≤ G.m
  compOf : Fin G.n → Option (Fin Gc.n)
  repOf : Fin Gc.n → Fin G.n
  compOf_s : compOf s = some sc
  compOf_repOf : ∀ c, compOf (repOf c) = some c
  compOf_isSome_iff : ∀ v, (compOf v).isSome ↔ G.Reachable s v
  compOf_eq_iff : ∀ u v, G.Reachable s u → G.Reachable s v →
    (compOf u = compOf v ↔ SameZeroComp G u v)
  dist_eq : ∀ v c, compOf v = some c → G.dist s v = Gc.dist sc c

end ZeroContraction
end SSSP.Outer
