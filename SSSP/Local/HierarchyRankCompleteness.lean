import SSSP.Local.HierarchyRankConstruction

/-! Every interroot or light interchild state arc is present in the actual
provenance graph. Thus its stored rank table certifies the required orders. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem lca_of_distinct_children {k : ℕ} (F : RootedForest k)
    (C c1 c2 u v : Fin k) (hp1 : F.parent c1=some C) (hp2 : F.parent c2=some C)
    (hne : c1≠c2) (hu : F.IsAncestor c1 u) (hv : F.IsAncestor c2 v) :
    F.lca u v=some C := by
  have hd1 := F.depth_parent c1 C hp1
  have hd2 := F.depth_parent c2 C hp2
  refine F.lca_unique (F.isAncestor_trans (F.isAncestor_parent hp1) hu)
    (F.isAncestor_trans (F.isAncestor_parent hp2) hv) ?_
  intro a hau hav
  by_contra hnot
  have hda : F.depth C+1≤F.depth a := by omega
  have hleft : F.ancestorAt a (F.depth C+1)=c1 := by
    rw [←hau.2,F.ancestorAt_ancestorAt hda hau.1]
    simpa only [←hd1] using hu.2
  have hright : F.ancestorAt a (F.depth C+1)=c2 := by
    rw [←hav.2,F.ancestorAt_ancestorAt hda hav.1]
    simpa only [←hd2] using hv.2
  exact hne (hleft.symm.trans hright)

 theorem hierarchyRankProjectionSpec_light {m states k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k)
    (src dst : Fin m→Fin states) (weight : Fin m→ℝ)
    (e : Fin m) (C c1 c2 : Fin k) (hp1 : F.parent c1=some C) (hp2 : F.parent c2=some C)
    (hne : c1≠c2) (hu : F.IsAncestor c1 (leaf (src e))) (hv : F.IsAncestor c2 (leaf (dst e)))
    (hlt : weight e<height C) :
    hierarchyRankProjectionSpec F height leaf src dst weight e=some ⟨some C,c1,c2,e⟩ := by
  have hlca := lca_of_distinct_children F C c1 c2 _ _ hp1 hp2 hne hu hv
  have hd1 := F.depth_parent c1 C hp1
  have hd2 := F.depth_parent c2 C hp2
  have hlu : F.depth C+1≤F.depth (leaf (src e)) := by have hh := hu.1; omega
  have hlv : F.depth C+1≤F.depth (leaf (dst e)) := by have hh := hv.1; omega
  have heu : F.ancestorAt (leaf (src e)) (F.depth C+1)=c1 := by simpa only [←hd1] using hu.2
  have hev : F.ancestorAt (leaf (dst e)) (F.depth C+1)=c2 := by simpa only [←hd2] using hv.2
  simp [hierarchyRankProjectionSpec,hlca,hlt,hlu,hlv,heu,hev,hne]

 theorem hierarchyRankProjectionSpec_roots {m states k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k)
    (src dst : Fin m→Fin states) (weight : Fin m→ℝ)
    (e : Fin m) (hne : F.rootOf (leaf (src e))≠F.rootOf (leaf (dst e))) :
    hierarchyRankProjectionSpec F height leaf src dst weight e=
      some ⟨none,F.rootOf (leaf (src e)),F.rootOf (leaf (dst e)),e⟩ := by
  have hnone : F.lca (leaf (src e)) (leaf (dst e))=none :=
    (F.lca_eq_none_iff _ _).mpr hne
  simp only [hierarchyRankProjectionSpec,hnone]

 theorem hierarchyRankTable_light {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k)
    (src dst : Fin m→Fin states) (weight : Fin m→ℝ)
    (hdag : (buildHierarchyRankGraph F queries height leaf src dst weight).val.IsDAG)
    (e : Fin m) (C c1 c2 : Fin k) (hp1 : F.parent c1=some C) (hp2 : F.parent c2=some C)
    (hne : c1≠c2) (hu : F.IsAncestor c1 (leaf (src e))) (hv : F.IsAncestor c2 (leaf (dst e)))
    (hlt : weight e<height C) :
    (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.val c1<
      (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.val c2 :=
  (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.property e _
    (hierarchyRankProjectionSpec_light F height leaf src dst weight e C c1 c2 hp1 hp2 hne hu hv hlt)

 theorem hierarchyRankTable_roots {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k)
    (src dst : Fin m→Fin states) (weight : Fin m→ℝ)
    (hdag : (buildHierarchyRankGraph F queries height leaf src dst weight).val.IsDAG)
    (e : Fin m) (hne : F.rootOf (leaf (src e))≠F.rootOf (leaf (dst e))) :
    (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.val (F.rootOf (leaf (src e)))<
      (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.val (F.rootOf (leaf (dst e))) :=
  (buildHierarchyRankTable F queries height leaf src dst weight hdag).val.property e _
    (hierarchyRankProjectionSpec_roots F height leaf src dst weight e hne)

end SSSP.Local
