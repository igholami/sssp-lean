import SSSP.Local.OwnerRootPathAncestry

/-! A retained parent edge separates precisely a rooted subtree from its
complement. All path/ancestor expressions in this module are erased geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

private theorem edge_endpoints_in_support :
    ∀{x y : Fin G.n} (path : G.Walk x y) {e : Fin G.m},
      e∈path.edgeList →G.u e∈path.support ∧G.v e∈path.support
  | _,_,.nil _,_,member=>by simp [Multigraph.Walk.edgeList] at member
  | _,_,.cons f step rest,e,member=>by
      simp only [Multigraph.Walk.edgeList,List.mem_cons] at member
      rcases member with rfl|member
      · rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ rest.head_mem_support⟩
        · exact ⟨List.mem_cons_of_mem _ rest.head_mem_support,List.mem_cons_self⟩
      · obtain ⟨source,target⟩:=edge_endpoints_in_support rest member
        exact ⟨List.mem_cons_of_mem _ source,List.mem_cons_of_mem _ target⟩

 theorem parentEdge_in_rootPath_iff (T : SpanningTree G) (root child parent x : Fin G.n)
    (e : Fin G.m) (member : e∈T.edges) (step : G.EdgeStep child parent e)
    (parentEq : (rootedOfTree T root).parent child=some parent) :
    e∈(treePath T x root).edgeList ↔(rootedOfTree T root).IsAncestor child x :=by
  constructor
  · intro edgeMem
    obtain ⟨source,target⟩:=edge_endpoints_in_support (treePath T x root) edgeMem
    apply (rootedAncestor_iff_mem_rootPath T root child x).mpr
    rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact source
    · exact target
  · intro ancestor
    have childMem:=(rootedAncestor_iff_mem_rootPath T root child x).mp ancestor
    obtain ⟨f,hf,hstep,edge,depth,path⟩:=treeParent_some_spec T root child parent parentEq
    have sameEdge : f=e :=by
      have h:=congrArg (fun path : G.Walk child parent=>path.edgeList)
        ((treePath_of_edge T hf hstep).symm.trans (treePath_of_edge T member step))
      simpa only [Multigraph.Walk.edgeList,List.cons.injEq,and_true] using h
    subst f
    rw [←treePath_split T childMem,walk_edgeList_append]
    apply List.mem_append_right
    rw [path]
    exact List.mem_cons_self

 theorem parentEdge_in_path_iff_separated (T : SpanningTree G) (root child parent x y : Fin G.n)
    (e : Fin G.m) (member : e∈T.edges) (step : G.EdgeStep child parent e)
    (parentEq : (rootedOfTree T root).parent child=some parent) :
    e∈(treePath T x y).edgeList ↔
      ((rootedOfTree T root).IsAncestor child x ∧¬(rootedOfTree T root).IsAncestor child y) ∨
      (¬(rootedOfTree T root).IsAncestor child x ∧(rootedOfTree T root).IsAncestor child y) :=by
  have hx:=(parentEdge_in_rootPath_iff T root child parent x e member step parentEq).symm.trans
    (mem_treePath_edgeList_iff_separates T member x root)
  have hy:=(parentEdge_in_rootPath_iff T root child parent y e member step parentEq).symm.trans
    (mem_treePath_edgeList_iff_separates T member y root)
  rw [mem_treePath_edgeList_iff_separates T member x y]
  tauto

 theorem walk_endpoints_mem_support {x y : Fin G.n} (path : G.Walk x y) {e : Fin G.m}
    (member : e∈path.edgeList) : G.u e∈path.support ∧G.v e∈path.support :=
  edge_endpoints_in_support path member

end SSSP.Local
