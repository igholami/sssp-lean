import SSSP.Local.HierarchyRankCompleteness

/-! Every actually projected provenance record retains its source arc and its
unique root/child group, with ancestry and strict-threshold certificates. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem parent_splitting_child {k : ℕ} (F : RootedForest k) (C v : Fin k)
    (hc : F.IsAncestor C v) (hd : F.depth C+1≤F.depth v) :
    F.parent (F.ancestorAt v (F.depth C+1))=some C := by
  let child := F.ancestorAt v (F.depth C+1)
  have hchild : F.IsAncestor child v := F.isAncestor_ancestorAt hd
  have hdchild : F.depth child=F.depth C+1 := F.depth_ancestorAt hd
  cases hp : F.parent child with
  | none=>have hz:=F.depth_root child hp;omega
  | some p=>
    have hdp := F.depth_parent child p hp
    have hpv := F.isAncestor_trans (F.isAncestor_parent hp) hchild
    have he : p=C := F.isAncestor_of_eq_depth hpv hc (by omega)
    simpa only [child,he] using hp

 theorem hierarchyRankProjectionSpec_witness {m states k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin states→Fin k)
    (src dst : Fin m→Fin states) (weight : Fin m→ℝ) (e : Fin m) (record : HierarchyRankRecord m k)
    (h : hierarchyRankProjectionSpec F height leaf src dst weight e=some record) :
    F.parent record.source=record.group ∧ F.parent record.target=record.group ∧
      F.IsAncestor record.source (leaf (src e)) ∧ F.IsAncestor record.target (leaf (dst e)) ∧
      record.source≠record.target ∧ record.origin=e ∧
      ∀C,record.group=some C→weight e<height C := by
  unfold hierarchyRankProjectionSpec at h
  cases hlca : F.lca (leaf (src e)) (leaf (dst e)) with
  | none=>
    simp only [hlca,Option.some.injEq] at h
    subst record
    refine ⟨F.parent_rootOf _,F.parent_rootOf _,F.isAncestor_rootOf _,F.isAncestor_rootOf _,?_,rfl,?_⟩
    · exact (F.lca_eq_none_iff _ _).mp hlca
    · intro C hC;cases hC
  | some C=>
    simp only [hlca] at h
    split_ifs at h with hlight hdepth hne <;> try cases h
    obtain ⟨hleft,hright⟩ := F.lca_is_common_ancestor hlca
    exact ⟨parent_splitting_child F C _ hleft hdepth.1,parent_splitting_child F C _ hright hdepth.2,
      F.isAncestor_ancestorAt hdepth.1,F.isAncestor_ancestorAt hdepth.2,hne,rfl,
      fun D hD=>by cases hD;exact hlight⟩
end SSSP.Local
