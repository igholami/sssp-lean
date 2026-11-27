import SSSP.Local.RetainedCorridorRemainingEdges
import SSSP.Local.RetainedCorridorWalkPathCost

/-! Mathematical median identities for maximum and length specifications. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph}

private theorem count_append {x y z : Fin G.n} (p : G.toMultigraph.Walk x y) (q : G.toMultigraph.Walk y z) :
    (p.append q).edges=p.edges+q.edges :=by
  rw [←(p.append q).edgeList_length,walk_edgeList_append,List.length_append,p.edgeList_length,q.edgeList_length]
private theorem count_reverse : ∀{x y : Fin G.n} (p : G.toMultigraph.Walk x y),p.reverse.edges=p.edges
  | _,_,.nil _=>rfl
  | _,_,.cons e step rest=>by
      rw [Multigraph.Walk.reverse,count_append,count_reverse]
      simp only [Multigraph.Walk.edges]

 theorem corridorMedian_facts (T : SpanningTree G.toMultigraph) (root a x y : Fin G.n)
    (ax : (rootedOfTree T root).IsAncestor a x) (ay : (rootedOfTree T root).IsAncestor a y)
    (onPath : a∈(treePath T x y).support) :
    corridorRemainingEdges T a x y=(treePath T x y).edgeList.toFinset ∧
      corridorDepthBudget (rootedOfTree T root) a x y=(treePath T x y).edges ∧
      D_T T x a+D_T T y a=D_T T x y :=by
  have reverseSet : (treePath T a y).edgeList.toFinset=(treePath T y a).edgeList.toFinset :=by
    ext e
    simp only [List.mem_toFinset]
    rw [←treePath_reverse T y a,walk_edgeList_reverse_mem]
  constructor
  · have split:=congrArg (fun path : G.toMultigraph.Walk x y=>path.edgeList.toFinset) (treePath_split T onPath)
    rw [walk_edgeList_append,List.toFinset_append,reverseSet] at split
    exact split
  constructor
  · have dx:=rootedAncestor_path_edges T root a x ax
    have dy:=rootedAncestor_path_edges T root a y ay
    have split:=congrArg (fun path : G.toMultigraph.Walk x y=>path.edges) (treePath_split T onPath)
    rw [count_append] at split
    have reverse : (treePath T a y).edges=(treePath T y a).edges:=by rw [←treePath_reverse T y a,count_reverse]
    rw [reverse] at split
    have lowerX:=ax.1
    have lowerY:=ay.1
    unfold corridorDepthBudget
    omega
  · rw [D_T_comm T y a]
    exact (D_T_eq_add_of_mem_treePath T onPath).symm

end SSSP.Local
