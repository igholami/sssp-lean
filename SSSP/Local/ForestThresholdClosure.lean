import SSSP.Local.RecordedForestHeightOrder

/-! A strict height increase above a node makes its subtree closed under the
non-strict bottleneck threshold at that node. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 theorem forest_ancestor_chain {k : ℕ} (F : RootedForest k) (a b v : Fin k)
    (ha : F.IsAncestor a v) (hb : F.IsAncestor b v) (hd : F.depth a≤F.depth b) : F.IsAncestor a b := by
  refine ⟨hd,?_⟩
  rw [←hb.2,F.ancestorAt_ancestorAt hd hb.1]
  exact ha.2

 theorem forest_threshold_subtree_closed {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ)
    (hm : ∀u p,F.parent u=some p→height u≤height p) (C x y R : Fin k)
    (hstrict : ∀p,F.parent C=some p→height C<height p)
    (hCx : F.IsAncestor C x) (hlca : F.lca x y=some R) (hR : height R≤height C) :
    F.IsAncestor C y := by
  obtain ⟨hRx,hRy⟩ := F.lca_is_common_ancestor hlca
  by_cases hd : F.depth C≤F.depth R
  · exact F.isAncestor_trans (forest_ancestor_chain F C R x hCx hRx hd) hRy
  · have hlt : F.depth R<F.depth C := by omega
    have hRC := forest_ancestor_chain F R C x hRx hCx (by omega)
    cases hp : F.parent C with
    | none=>have hz:=F.depth_root C hp;omega
    | some p=>
      have hne : R≠C := by intro he;subst R;omega
      have hRp := F.isAncestor_of_parent_ne hp hRC hne
      have hh := forestHeight_ancestor F height hm R p hRp
      have hgreater := hstrict p hp
      exact False.elim (not_lt_of_ge (hh.trans hR) hgreater)
end SSSP.Local
