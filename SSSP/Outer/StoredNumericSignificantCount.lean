import SSSP.Outer.StoredNumericBlockVertexEquivalence
import SSSP.Primitives.IndexedTreeConnectivity

/-! The number of significant retained edges is independent of the MST chosen
by the actual materialized graph algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base)

 theorem numericFilteredTreeReachable_iff (P : ℝ→Prop) (B : Fin stars.blocks.size)
    (i j : Fin (stars.trees B).data.graph.n) :
    ReachableIn (stars.trees B).data.graph
      ((stars.trees B).selection.tree.edges.filter (fun e =>P ((stars.trees B).data.graph.w e))) i j ↔
    Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) P)
      ((stars.trees B).data.state i) ((stars.trees B).data.state j) := by
  exact indexedSelectedReachable_iff
    (fun B =>(stars.trees B).data.graph) (fun B =>(stars.trees B).selection.tree.edges)
    (fun B =>(stars.trees B).data.state) stars.blocks.stateBlock
    (fun B i =>by rw [←stars.source.part_eq];exact (stars.trees B).data.state_part i)
    (fun B =>(stars.trees B).data.state_injective) P B i j

noncomputable def paperBlockVertex (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (i : Fin (blockSize (outerRadialParams D cert hmst) B)) : Fin prep.special.size :=
  prep.special.index (.ord (blockStateEquiv _ B i).val)

 theorem paperBlockSelectedStep_iff_indexed (P : ℝ→Prop) (u v : Fin prep.special.size) :
    paperBlockSelectedStep (prep:=prep) P u v ↔
    indexedSelectedStep (blockMultigraph (outerRadialParams D cert hmst))
      (fun B =>(blockMST (outerRadialParams D cert hmst) B).edges)
      (paperBlockVertex (prep:=prep)) P u v := by
  constructor
  · rintro ⟨x,y,w,hu,hv,⟨B,e,he,hw,hs⟩,hP⟩
    rcases hs with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨B,_,_,e,he,Or.inl ⟨rfl,rfl⟩,
        by change prep.special.index (.ord _)=u;rw [hx];exact hu.symm,
        by change prep.special.index (.ord _)=v;rw [hy];exact hv.symm,hw ▸ hP⟩
    · exact ⟨B,_,_,e,he,Or.inr ⟨rfl,rfl⟩,
        by change prep.special.index (.ord _)=u;rw [hx];exact hu.symm,
        by change prep.special.index (.ord _)=v;rw [hy];exact hv.symm,hw ▸ hP⟩
  · rintro ⟨B,i,j,e,he,hs,hi,hj,hP⟩
    refine ⟨(blockStateEquiv _ B i).val,(blockStateEquiv _ B j).val,_,hi.symm,hj.symm,
      ⟨B,e,he,rfl,?_⟩,hP⟩
    rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact Or.inl ⟨congrArg (fun z =>(blockStateEquiv _ B z).val) hu,
        congrArg (fun z =>(blockStateEquiv _ B z).val) hv⟩
    · exact Or.inr ⟨congrArg (fun z =>(blockStateEquiv _ B z).val) hu,
        congrArg (fun z =>(blockStateEquiv _ B z).val) hv⟩

 theorem paperFilteredTreeReachable_iff (P : ℝ→Prop)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (i j : Fin (blockSize (outerRadialParams D cert hmst) B)) :
    ReachableIn (blockMultigraph (outerRadialParams D cert hmst) B)
      ((blockMST (outerRadialParams D cert hmst) B).edges.filter
        (fun e =>P ((blockMultigraph (outerRadialParams D cert hmst) B).w e))) i j ↔
    Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep) P)
      (paperBlockVertex (prep:=prep) B i) (paperBlockVertex (prep:=prep) B j) := by
  let owner : Fin prep.special.size→Fin (outerRadialParams D cert hmst).numBlocks := fun v =>
    match prep.special.index.symm v with
    | .ord x =>(outerRadialParams D cert hmst).blockOf x
    | _ =>(outerRadialParams D cert hmst).blockOf (outerFallbackState D cert hmst)
  have correct : ∀B i,owner (paperBlockVertex (prep:=prep) B i)=B := by
    intro B i
    change (match prep.special.index.symm (prep.special.index (.ord (blockStateEquiv _ B i).val)) with
      | .ord x =>(outerRadialParams D cert hmst).blockOf x | _ =>_)=B
    rw [Equiv.symm_apply_apply]
    exact (blockStateEquiv _ B i).property
  have inj : ∀B,Function.Injective (paperBlockVertex (prep:=prep) B) := by
    intro B i j he
    exact (blockStateEquiv _ B).injective (Subtype.ext (AugState.ord.inj (prep.special.index.injective he)))
  have h := indexedSelectedReachable_iff (blockMultigraph (outerRadialParams D cert hmst))
    (fun B =>(blockMST (outerRadialParams D cert hmst) B).edges)
    (paperBlockVertex (prep:=prep)) owner correct inj P B i j
  have rel : indexedSelectedStep (blockMultigraph (outerRadialParams D cert hmst))
      (fun B =>(blockMST (outerRadialParams D cert hmst) B).edges)
      (paperBlockVertex (prep:=prep)) P=paperBlockSelectedStep (prep:=prep) P := by
    funext u v
    exact propext (paperBlockSelectedStep_iff_indexed P u v).symm
  rw [rel] at h
  exact h

 theorem numericSignificantCount_eq (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    ((stars.trees (grid.paperBlock B)).selection.tree.edges.filter
      (fun e =>grid.cutoff (grid.paperBlock B)≤(stars.trees (grid.paperBlock B)).data.graph.w e)).card=
    ((blockMST (outerRadialParams D cert hmst) B).edges.filter
      (fun e =>grid.cutoff (grid.paperBlock B)≤(blockMultigraph (outerRadialParams D cert hmst) B).w e)).card := by
  symm
  apply SpanningTree.threshold_card_eq_of_connected_equiv
    (blockMST (outerRadialParams D cert hmst) B) (stars.trees (grid.paperBlock B)).selection.tree
    (blockSize_pos _ B) (stars.source.nonempty _) (grid.cutoff (grid.paperBlock B))
    (numericBlockVertexEquiv grid B)
  intro i j
  let P : ℝ→Prop := fun w =>w<grid.cutoff (grid.paperBlock B)
  have hp := paperFilteredTreeReachable_iff (prep:=prep) P B i j
  have hn := numericFilteredTreeReachable_iff (stars:=stars) P (grid.paperBlock B)
    (numericBlockVertexEquiv grid B i) (numericBlockVertexEquiv grid B j)
  rw [numericBlockVertexEquiv_state,numericBlockVertexEquiv_state] at hn
  exact hp.trans ((numericBlockSelectedConnected_iff grid P
    (fun h hlt =>h.trans_lt hlt) _ _).symm.trans hn.symm)

 theorem numericSignificantListLength_eq (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    ((stars.trees (grid.paperBlock B)).selection.selected.filter
      (fun e =>decide (grid.cutoff (grid.paperBlock B)≤(stars.trees (grid.paperBlock B)).data.graph.w e))).length=
    ((blockMST (outerRadialParams D cert hmst) B).edges.filter
      (fun e =>grid.cutoff (grid.paperBlock B)≤(blockMultigraph (outerRadialParams D cert hmst) B).w e)).card := by
  rw [←List.toFinset_card_of_nodup ((stars.trees (grid.paperBlock B)).selection.selected_nodup.filter _)]
  simp only [List.toFinset_filter,(stars.trees (grid.paperBlock B)).selection.selected_spec,decide_eq_true_eq]
  exact numericSignificantCount_eq grid B
end SSSP.Outer
