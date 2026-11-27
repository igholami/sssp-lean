import SSSP.Auxiliary.OwnerLocalConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical

theorem normalizedRoot_all_of_mem {phys : Multigraph} {graph : StateGraph phys}
 (NH : NormalizedHierarchy graph)
 (hsingle : ∃r∈NH.rootOrder,∀x,NH.forest.IsAncestor r (NH.leaf x))
 (r : Fin NH.K) (hr : r∈NH.rootOrder) : ∀x,NH.forest.IsAncestor r (NH.leaf x) := by
 obtain ⟨root,hroot,hall⟩ := hsingle
 obtain ⟨x,hx,hrest⟩ := NH.fSubtree_spec r
 have hdepth : NH.forest.depth root=NH.forest.depth r := by
   rw [NH.forest.depth_root root ((NH.rootOrder_mem root).mp hroot),
     NH.forest.depth_root r ((NH.rootOrder_mem r).mp hr)]
 have he : root=r := NH.forest.isAncestor_of_eq_depth (hall x) hx hdepth
 exact he ▸ hall

noncomputable def readNormalizedLocalRoot {phys : Multigraph} {graph : StateGraph phys}
 (NH : NormalizedHierarchy graph)
 (hsingle : ∃r∈NH.rootOrder,∀x,NH.forest.IsAncestor r (NH.leaf x)) :
 Comp {r : Fin NH.K // r∈NH.rootOrder ∧∀x,NH.forest.IsAncestor r (NH.leaf x)} :=
 have hne : NH.rootOrder≠[] := by
   intro h
   obtain ⟨r,hr,hrest⟩ := hsingle
   rw [h] at hr
   exact List.not_mem_nil hr
 let r := NH.rootOrder.head hne
 have hr : r∈NH.rootOrder := List.head_mem hne
 Comp.emit .arrayRead ⟨r,hr,normalizedRoot_all_of_mem NH hsingle r hr⟩

theorem readNormalizedLocalRoot_cost {phys : Multigraph} {graph : StateGraph phys}
 (NH : NormalizedHierarchy graph)
 (hsingle : ∃r∈NH.rootOrder,∀x,NH.forest.IsAncestor r (NH.leaf x)) :
 (readNormalizedLocalRoot NH hsingle).cost=1 := rfl

end SSSP.Auxiliary
