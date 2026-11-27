import SSSP.Local.OwnerDeletedComponentAnchor

/-! Anchors classify precisely the components of the tree after deleting
marked vertices. All walks and sets below are mathematical proof objects. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

private theorem anchor_eq_of_walk (T : SpanningTree G) (root : Fin G.n) (pivot : Fin G.n→Bool) :
    ∀{x y : Fin G.n} (path : G.Walk x y),
      (∀e∈path.edgeList,e∈T.edges)→(∀v∈path.support,pivot v=false)→
      deletedComponentAnchor (rootedOfTree T root) pivot x=deletedComponentAnchor (rootedOfTree T root) pivot y
  | _,_,.nil _,_,_=>rfl
  | _,_,.cons e step rest,edges,avoid=>by
      have sourceMark:=avoid _ List.mem_cons_self
      have middleMark:=avoid _ (List.mem_cons_of_mem _ rest.head_mem_support)
      have restEqual:=anchor_eq_of_walk T root pivot rest
        (fun f member=>edges f (List.mem_cons_of_mem _ member))
        (fun v member=>avoid v (List.mem_cons_of_mem _ member))
      rcases rootedOfTree_edge_orient T root (edges e List.mem_cons_self) step with parent|parent
      · exact (deletedComponentAnchor_parent _ _ _ _ parent sourceMark middleMark).trans restEqual
      · exact (deletedComponentAnchor_parent _ _ _ _ parent middleMark sourceMark).symm.trans restEqual

 theorem deletedComponentAnchor_eq_of_path (T : SpanningTree G) (root : Fin G.n) (pivot : Fin G.n→Bool)
    (x y : Fin G.n) (avoid : ∀v∈(treePath T x y).support,pivot v=false) :
    deletedComponentAnchor (rootedOfTree T root) pivot x=deletedComponentAnchor (rootedOfTree T root) pivot y :=
  anchor_eq_of_walk T root pivot (treePath T x y)
    ((walkUsesOnly_iff_mem_edgeList _ _).mp (treePath_usesOnly T x y)) avoid

 theorem deletedComponentAnchor_path_avoids (T : SpanningTree G) (root : Fin G.n) (pivot : Fin G.n→Bool)
    (x : Fin G.n) (notMarked : pivot x=false) :
    ∀v∈(treePath T x (deletedComponentAnchor (rootedOfTree T root) pivot x)).support,pivot v=false :=by
  have general : ∀d (x : Fin G.n),(rootedOfTree T root).depth x=d→pivot x=false→
      ∀v∈(treePath T x (deletedComponentAnchor (rootedOfTree T root) pivot x)).support,pivot v=false :=by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih=>
        intro x depth notMarked
        cases parent : (rootedOfTree T root).parent x with
        | none=>
            have anchor : deletedComponentAnchor (rootedOfTree T root) pivot x=x :=by
              rw [deletedComponentAnchor_recurrence]
              simp [notMarked,parent]
            rw [anchor,treePath_self]
            intro v member
            simp only [Multigraph.Walk.support,List.mem_singleton] at member
            simpa only [member] using notMarked
        | some p=>
            cases markedParent : pivot p with
            | true=>
                have anchor : deletedComponentAnchor (rootedOfTree T root) pivot x=x :=by
                  rw [deletedComponentAnchor_recurrence]
                  simp [notMarked,parent,markedParent]
                rw [anchor,treePath_self]
                intro v member
                simp only [Multigraph.Walk.support,List.mem_singleton] at member
                simpa only [member] using notMarked
            | false=>
                rw [deletedComponentAnchor_parent _ _ x p parent notMarked markedParent]
                have lower:=(rootedOfTree T root).depth_parent x p parent
                have rest:=ih _ (by omega) p rfl markedParent
                obtain ⟨e,edge,step,_,_,_⟩:=treeParent_some_spec T root x p parent
                intro v member
                rcases treePath_mem_support_of_append T x p _ v member with first|second
                · have pathEq:=treePath_of_edge T edge step
                  rw [pathEq] at first
                  simp only [Multigraph.Walk.support,List.mem_cons,List.not_mem_nil,or_false] at first
                  rcases first with rfl|rfl
                  · exact notMarked
                  · exact markedParent
                · exact rest v second
  exact general _ x rfl notMarked

 theorem deletedComponentAnchor_eq_iff_path (T : SpanningTree G) (root : Fin G.n) (pivot : Fin G.n→Bool)
    (x y : Fin G.n) (nx : pivot x=false) (ny : pivot y=false) :
    deletedComponentAnchor (rootedOfTree T root) pivot x=deletedComponentAnchor (rootedOfTree T root) pivot y ↔
      ∀v∈(treePath T x y).support,pivot v=false :=by
  refine ⟨?_,deletedComponentAnchor_eq_of_path T root pivot x y⟩
  intro same v member
  rcases treePath_mem_support_of_append T x (deletedComponentAnchor (rootedOfTree T root) pivot x) y v member with first|second
  · exact deletedComponentAnchor_path_avoids T root pivot x nx v first
  · rw [same,←treePath_reverse T y _,walk_support_reverse_mem] at second
    exact deletedComponentAnchor_path_avoids T root pivot y ny v second

end SSSP.Local
