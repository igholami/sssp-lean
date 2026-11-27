import SSSP.Local.OwnerParentEdgeSeparation

/-! The Steiner subtree contains an adjacent tree edge exactly when some
marked-to-marked path uses that edge. This is proof-only cut geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

 theorem treePath_cutSide_of_mem (T : SpanningTree G) (e : Fin G.m) (member : e∈T.edges)
    (a b v : Fin G.n) (onPath : v∈(treePath T a b).support)
    (sameEnds : a∈fundamentalCut T e ↔b∈fundamentalCut T e) :
    v∈fundamentalCut T e ↔a∈fundamentalCut T e :=by
  have notEdge : e∉(treePath T a b).edgeList :=by
    rw [mem_treePath_edgeList_iff_separates T member a b]
    tauto
  have notPrefix : e∉(treePath T a v).edgeList :=by
    intro yes
    apply notEdge
    rw [←treePath_split T onPath,walk_edgeList_append]
    exact List.mem_append_left _ yes
  have notSeparated : ¬((a∈fundamentalCut T e ∧v∉fundamentalCut T e) ∨
      (a∉fundamentalCut T e ∧v∈fundamentalCut T e)) :=by
    exact fun h=>notPrefix ((mem_treePath_edgeList_iff_separates T member a v).mpr h)
  tauto

 theorem steiner_adjacent_has_marked_path {G : PosGraph} (T : SpanningTree G.toMultigraph) (b : ℕ)
    (x y : Fin G.n) (e : Fin G.m) (member : e∈T.edges) (step : G.toMultigraph.EdgeStep x y e)
    (hx : x∈steinerSet G T b) (hy : y∈steinerSet G T b) :
    ∃a∈markSetA0 G T b,∃c∈markSetA0 G T b,e∈(treePath T a c).edgeList :=by
  classical
  by_contra absent
  obtain ⟨anchor,anchorMem⟩:=markSetA0_nonempty G T b
  have sameMarks : ∀a∈markSetA0 G T b,
      anchor∈fundamentalCut T e ↔a∈fundamentalCut T e :=by
    intro a ha
    by_contra separated
    have crossing : (anchor∈fundamentalCut T e ∧a∉fundamentalCut T e) ∨
        (anchor∉fundamentalCut T e ∧a∈fundamentalCut T e) :=by tauto
    exact absent ⟨anchor,anchorMem,a,ha,(mem_treePath_edgeList_iff_separates T member anchor a).mpr crossing⟩
  have sameSteiner : ∀v∈steinerSet G T b,v∈fundamentalCut T e ↔anchor∈fundamentalCut T e :=by
    intro v hv
    obtain ⟨a,ha,c,hc,path⟩:=(Finset.mem_filter.mp hv).2
    have sameEnds : a∈fundamentalCut T e ↔c∈fundamentalCut T e :=(sameMarks a ha).symm.trans (sameMarks c hc)
    exact (treePath_cutSide_of_mem T e member a c v path sameEnds).trans (sameMarks a ha).symm
  have edgeXY : e∈(treePath T x y).edgeList :=by
    rw [treePath_of_edge T member step]
    exact List.mem_cons_self
  have separated:=(mem_treePath_edgeList_iff_separates T member x y).mp edgeXY
  have sideX:=sameSteiner x hx
  have sideY:=sameSteiner y hy
  tauto

end SSSP.Local
