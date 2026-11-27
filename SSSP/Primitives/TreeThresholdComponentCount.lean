import SSSP.Primitives.MST

/-! A tree has exactly one more cutoff component than retained edges above the
cutoff. This identity holds for every spanning tree, including parallel graphs. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem SpanningTree.forest_subset {G : Multigraph} (tree : SpanningTree G)
    {edges : Finset (Fin G.m)} (subset : edges⊆tree.edges) : IsForest G edges := by
  intro e he reach
  apply tree.acyclic e (subset he)
  exact reachableIn_mono (Finset.erase_subset_erase e subset) reach

 theorem SpanningTree.threshold_components {G : Multigraph} (tree : SpanningTree G)
    (hn : 1≤G.n) (cutoff : ℝ) :
    (tree.edges.filter (fun e =>cutoff≤G.w e)).card+1=
      numComponents G (tree.edges.filter (fun e =>G.w e<cutoff)) := by
  have forest := tree.forest_subset (Finset.filter_subset (fun e =>G.w e<cutoff) tree.edges)
  have count := (isForest_iff_numComponents_add_card G _).mp forest
  have total := tree.card_edges hn
  have split := Finset.card_filter_add_card_filter_not (s:=tree.edges) (p:=fun e =>G.w e<cutoff)
  simp only [not_lt] at split
  omega

 theorem numComponents_eq_of_reachable_equiv {G H : Multigraph}
    (left : Finset (Fin G.m)) (right : Finset (Fin H.m))
    (index : Fin G.n ≃ Fin H.n)
    (same : ∀x y,ReachableIn G left x y ↔ ReachableIn H right (index x) (index y)) :
    numComponents G left=numComponents H right := by
  classical
  let eqv : Quotient (reachableSetoid G left) ≃ Quotient (reachableSetoid H right) := {
    toFun := Quotient.map index (fun x y h =>(same x y).mp h)
    invFun := Quotient.map index.symm (fun x y h =>by
      apply (same (index.symm x) (index.symm y)).mpr
      change ReachableIn H right x y at h
      simpa only [Equiv.apply_symm_apply] using h)
    left_inv := fun q =>Quotient.inductionOn q fun x =>by
      change Quotient.mk _ (index.symm (index x))=Quotient.mk _ x
      rw [Equiv.symm_apply_apply]
    right_inv := fun q =>Quotient.inductionOn q fun x =>by
      change Quotient.mk _ (index (index.symm x))=Quotient.mk _ x
      rw [Equiv.apply_symm_apply] }
  exact Fintype.card_congr eqv

 theorem SpanningTree.threshold_card_eq_of_connected_equiv {G H : Multigraph}
    (left : SpanningTree G) (right : SpanningTree H) (hn : 1≤G.n) (hm : 1≤H.n)
    (cutoff : ℝ) (index : Fin G.n ≃ Fin H.n)
    (same : ∀x y,ReachableIn G (left.edges.filter (fun e =>G.w e<cutoff)) x y ↔
      ReachableIn H (right.edges.filter (fun e =>H.w e<cutoff)) (index x) (index y)) :
    (left.edges.filter (fun e =>cutoff≤G.w e)).card=
      (right.edges.filter (fun e =>cutoff≤H.w e)).card := by
  have hleft := left.threshold_components hn cutoff
  have hright := right.threshold_components hm cutoff
  have hc := numComponents_eq_of_reachable_equiv _ _ index same
  omega
end SSSP.Primitives
