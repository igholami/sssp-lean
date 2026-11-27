import SSSP.Local.RetainedCorridorWalkDepthCost
import SSSP.Local.OwnerRootPathAncestry

/-! The mathematical depth potential equals the number of tree-path edges
at the median. Consequently actual fuel from the node-count register gives
a sharp per-path cost, not a node-count charge for each component. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

private theorem edgeCount_append {x y z : Fin G.n} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).edges=p.edges+q.edges :=by
  rw [←(p.append q).edgeList_length,walk_edgeList_append,List.length_append,p.edgeList_length,q.edgeList_length]

private theorem edgeCount_reverse : ∀{x y : Fin G.n} (p : G.Walk x y),p.reverse.edges=p.edges
  | _,_,.nil _=>rfl
  | _,_,.cons e step rest=>by
      rw [Multigraph.Walk.reverse,edgeCount_append,edgeCount_reverse]
      simp only [Multigraph.Walk.edges]

 theorem rootedAncestor_path_edges (T : SpanningTree G) (root a x : Fin G.n)
    (ancestor : (rootedOfTree T root).IsAncestor a x) :
    (treePath T x a).edges=(rootedOfTree T root).depth x-(rootedOfTree T root).depth a :=by
  have member:=(rootedAncestor_iff_mem_rootPath T root a x).mp ancestor
  have split:=congrArg (fun path : G.Walk x root=>path.edges) (treePath_split T member)
  rw [edgeCount_append] at split
  change (treePath T x a).edges+(rootedOfTree T root).depth a=(rootedOfTree T root).depth x at split
  omega

 theorem exists_corridorPathBudget (T : SpanningTree G) (root x y : Fin G.n) :
    ∃a,(rootedOfTree T root).IsAncestor a x ∧(rootedOfTree T root).IsAncestor a y ∧
      corridorDepthBudget (rootedOfTree T root) a x y=(treePath T x y).edges :=by
  obtain ⟨a,onPath,onYRoot,onRootX⟩:=treePath_median T x y root
  have ax : (rootedOfTree T root).IsAncestor a x:=by
    apply (rootedAncestor_iff_mem_rootPath T root a x).mpr
    rw [←treePath_reverse T root x,walk_support_reverse_mem]
    exact onRootX
  have ay : (rootedOfTree T root).IsAncestor a y:=
    (rootedAncestor_iff_mem_rootPath T root a y).mpr onYRoot
  refine ⟨a,ax,ay,?_⟩
  have dx:=rootedAncestor_path_edges T root a x ax
  have dy:=rootedAncestor_path_edges T root a y ay
  have split:=congrArg (fun path : G.Walk x y=>path.edges) (treePath_split T onPath)
  rw [edgeCount_append] at split
  have reverse : (treePath T a y).edges=(treePath T y a).edges:=by
    rw [←treePath_reverse T y a,edgeCount_reverse]
  rw [reverse] at split
  have lowerX:=ax.1
  have lowerY:=ay.1
  unfold corridorDepthBudget
  omega

 theorem walkCorridorMaximum_cost_path {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (fuel : ℕ) (x y : Fin G.n) (best : CorridorCandidate G) (enough : (treePath T x y).edges≤fuel) :
    (walkCorridorMaximum input fuel x y best).cost≤43*(treePath T x y).edges+2 :=by
  obtain ⟨a,ax,ay,budget⟩:=exists_corridorPathBudget T root x y
  have adequate : corridorDepthBudget (rootedOfTree T root) a x y≤fuel:=by rw [budget];exact enough
  have bound:=walkCorridorMaximum_cost_ancestor input fuel x y a best ax ay adequate
  simpa only [budget] using bound

 theorem walkCorridorMaximum_cost_nodeWord {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) :
    (walkCorridorMaximum input input.graph.nWord x y best).cost≤43*(treePath T x y).edges+2 :=by
  apply walkCorridorMaximum_cost_path
  have bound:=(treePath T x y).nodup_edges_lt (treePath_nodup T x y)
  rw [input.graph.nWord_eq]
  exact bound.le

end SSSP.Local
