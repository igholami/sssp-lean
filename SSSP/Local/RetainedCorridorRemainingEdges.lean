import SSSP.Local.RetainedCorridorParentPath
import SSSP.Local.RetainedCorridorAdvanceGeometry

/-! Erased remaining-edge sets for the two ancestor arms. The actual step
removes exactly its returned crossed edge from these mathematical sets. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

noncomputable def corridorRemainingEdges (T : SpanningTree G.toMultigraph) (a x y : Fin G.n) : Finset (Fin G.m) :=
  (treePath T x a).edgeList.toFinset ∪(treePath T y a).edgeList.toFinset

 theorem advanceCorridorMaximum_remaining (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G.toMultigraph) (different : x≠y) (a : Fin G.n)
    (ax : (rootedOfTree T root).IsAncestor a x) (ay : (rootedOfTree T root).IsAncestor a y) :
    ∃edge : CorridorCandidate G.toMultigraph,
      corridorRemainingEdges T a x y=insert edge.id
        (corridorRemainingEdges T a (advanceCorridorMaximum input x y best different).val.left
          (advanceCorridorMaximum input x y best different).val.right) ∧
      (advanceCorridorMaximum input x y best different).val.best=(chooseCorridorCandidate best edge).val ∧
      D_T T x a+D_T T y a=(advanceCorridorMaximum input x y best different).val.crossedWeight+
        (D_T T (advanceCorridorMaximum input x y best different).val.left a+
          D_T T (advanceCorridorMaximum input x y best different).val.right a) :=by
  have ancestry:=advanceCorridorMaximum_ancestor input x y best different a ax ay
  rcases advanceCorridorMaximum_data input x y best different with
    ⟨edge,child,valid,parent,fixed,weight,chosen⟩|⟨edge,child,valid,parent,fixed,weight,chosen⟩
  · obtain ⟨step,path⟩:=corridorCandidate_parent_path input edge valid x _ a child parent ancestry.1
    have length:=corridorCandidate_parent_length input edge valid x _ a child parent ancestry.1
    refine ⟨edge,?_,chosen,?_⟩
    · unfold corridorRemainingEdges
      rw [path,fixed]
      simp only [Multigraph.Walk.edgeList,List.toFinset_cons,Finset.insert_union]
    · rw [fixed,weight,length]
      ring
  · obtain ⟨step,path⟩:=corridorCandidate_parent_path input edge valid y _ a child parent ancestry.2
    have length:=corridorCandidate_parent_length input edge valid y _ a child parent ancestry.2
    refine ⟨edge,?_,chosen,?_⟩
    · unfold corridorRemainingEdges
      rw [path,fixed]
      simp only [Multigraph.Walk.edgeList,List.toFinset_cons,Finset.union_insert]
    · rw [fixed,weight,length]
      ring

end SSSP.Local
