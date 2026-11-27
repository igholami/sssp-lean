import SSSP.Primitives.TreeForest
set_option autoImplicit false
namespace SSSP.Primitives
variable {k : ℕ} (F : RootedForest k)

theorem leaf_ancestor_eq {leaf v : Fin k} (h : ∀q,F.parent q≠some leaf)
    (ha : F.IsAncestor leaf v) : leaf=v := by
  by_contra hne
  have hd : F.depth leaf+1≤F.depth v := by
    have hh := ha.1
    have hneq : F.depth leaf≠F.depth v := fun he =>
      hne (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) he)
    omega
  let child := F.ancestorAt v (F.depth leaf+1)
  have hc : F.IsAncestor child v := F.isAncestor_ancestorAt hd
  have hdc : F.depth child=F.depth leaf+1 := F.depth_ancestorAt hd
  cases hp : F.parent child with
  | none => have := F.depth_root child hp;omega
  | some parent =>
    have hdp := F.depth_parent child parent hp
    have hpa := F.isAncestor_trans (F.isAncestor_parent hp) hc
    have he : parent=leaf := F.isAncestor_of_eq_depth hpa ha (by omega)
    exact h child (he ▸ hp)

theorem leaf_parent_lca {leaf parent v : Fin k} (hp : F.parent leaf=some parent)
    (hleaf : ∀q,F.parent q≠some leaf) (hv : leaf≠v) (ha : F.IsAncestor parent v) :
    F.lca leaf v=some parent := by
  apply F.lca_unique (F.isAncestor_parent hp) ha
  intro a hal hav
  have hd := hal.1
  have hdp := F.depth_parent leaf parent hp
  by_contra hnot
  have hde : F.depth a=F.depth leaf := by omega
  have he : a=leaf := F.isAncestor_of_eq_depth hal (F.isAncestor_refl leaf) hde
  subst a
  exact hv (leaf_ancestor_eq F hleaf hav)

end SSSP.Primitives
