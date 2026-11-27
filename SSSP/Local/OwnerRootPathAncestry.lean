import SSSP.Local.OwnerDecomposition

/-! Erased rooted-path geometry used to identify active Steiner parent edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

 theorem rootedAncestor_iff_mem_rootPath (T : SpanningTree G) (root a v : Fin G.n) :
    (rootedOfTree T root).IsAncestor a v ↔a∈(treePath T v root).support :=by
  cases parent : (rootedOfTree T root).parent v with
  | none=>
      have same : v=root:=(treeParent_eq_none_iff T root v).mp parent
      subst v
      rw [treePath_self]
      change (rootedOfTree T root).IsAncestor a root ↔a∈[root]
      simp only [List.mem_singleton]
      constructor
      · intro h
        exact (rootedOfTree T root).isAncestor_antisymm h (rootedOfTree_isAncestor_root T root a)
      · intro same
        subst a
        exact (rootedOfTree T root).isAncestor_refl root
  | some p=>
      obtain ⟨e,member,step,edge,depth,path⟩:=treeParent_some_spec T root v p parent
      have smaller:=rootedAncestor_iff_mem_rootPath T root a p
      rw [path]
      change (rootedOfTree T root).IsAncestor a v ↔a∈v::(treePath T p root).support
      rw [List.mem_cons,←smaller]
      constructor
      · intro h
        by_cases same : a=v
        · exact Or.inl same
        · exact Or.inr ((rootedOfTree T root).isAncestor_of_parent_ne parent h same)
      · rintro (same|ancestor)
        · subst a
          exact (rootedOfTree T root).isAncestor_refl v
        · exact (rootedOfTree T root).isAncestor_trans ancestor ((rootedOfTree T root).isAncestor_parent parent)
termination_by (rootedOfTree T root).depth v
decreasing_by
  have h:=(rootedOfTree T root).depth_parent v p parent
  omega

end SSSP.Local
