import SSSP.Outer.StoredNumericGlobalOriginals
import SSSP.Outer.StoredNumericInnerEventMembership

/-! Every selected numeric block edge below a strict threshold is represented
in global record closure: a stored aligned significant record, an already equal
cutoff part, or an already contracted unaligned block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (actual : StoredNumericGlobalTerminals prelude parts)
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

 theorem numericTerminalEndpoint_state (u : Fin prep.special.size) :
    numericTerminalEndpoint actual (Fin.castAdd G.n u)=Fin.castAdd G.n (actual.stateTerminal u) := by
  simp only [numericTerminalEndpoint,Fin.val_castAdd,u.isLt,dite_true]

 theorem numericTerminalEndpoint_aux (v : Fin G.n) :
    numericTerminalEndpoint actual (Fin.natAdd prep.special.size v)=Fin.natAdd actual.partition.size v := by
  unfold numericTerminalEndpoint
  have hnot : ¬(Fin.natAdd prep.special.size v).val<prep.special.size := by simp only [Fin.val_natAdd];omega
  simp only [hnot,dite_false]
  apply Fin.ext
  simp only [Fin.val_natAdd]
  omega

noncomputable def numericGlobalState (u : Fin prep.special.size) : Fin (actual.partition.size+G.n) :=
  Fin.castAdd G.n (actual.stateTerminal u)

noncomputable def numericSelectedGlobalRecord (B : Fin stars.blocks.size) (e : Fin (stars.trees B).data.graph.m) :
    WeightedMergeRecord (actual.partition.size+G.n) :=
  (numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.u e)),
    numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.v e)),(stars.trees B).data.graph.w e)

 theorem numericSelectedGlobalRecord_mem (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true) (e : Fin (stars.trees B).data.graph.m)
    (selected : e∈(stars.trees B).selection.selected) (above : prelude.cutoff B≤(stars.trees B).data.graph.w e) :
    numericSelectedGlobalRecord actual B e∈
      (buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val.map ClassifiedJoinRecord.original := by
  have hmem : e∈(readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val.map
      StoredNumericSignificantEdge.edge := by
    rw [readStoredNumericSignificantEdges_ids]
    exact List.mem_filter.mpr ⟨selected,decide_eq_true above⟩
  obtain ⟨source,hs,he⟩ := List.mem_map.mp hmem
  rw [buildStoredNumericGlobalEvents_originals]
  apply List.mem_map.mpr
  refine ⟨storedNumericAlignedOriginal prelude parts source,?_,?_⟩
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨B,List.mem_finRange _,?_⟩
    simp only [hal,ite_true]
    exact List.mem_map.mpr ⟨source,hs,rfl⟩
  · unfold relabelNumericRecord storedNumericAlignedOriginal numericSelectedGlobalRecord numericGlobalState
    rw [numericTerminalEndpoint_state,numericTerminalEndpoint_state,source.source_eq,source.target_eq,source.weight_eq,he]

 theorem numericSelectedEdge_globalRecords (W : ℝ) (B : Fin stars.blocks.size)
    (e : Fin (stars.trees B).data.graph.m) (selected : e∈(stars.trees B).selection.selected)
    (below : (stars.trees B).data.graph.w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.u e)))
      (numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.v e))) := by
  by_cases hal : prelude.alignment.alignment.aligned B=true
  · by_cases above : prelude.cutoff B≤(stars.trees B).data.graph.w e
    · apply Relation.EqvGen.rel
      exact ⟨_,numericSelectedGlobalRecord_mem actual cuts hcuts B hal e selected above,below⟩
    · have hp := numericSelectedBelow_part_eq (parts:=parts) B e selected (lt_of_not_ge above)
      have heq : numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.u e))=
          numericGlobalState actual ((stars.trees B).data.state ((stars.trees B).data.graph.v e)) :=
        congrArg (fun p =>Fin.castAdd G.n (actual.partition.part p)) hp
      rw [heq]
      exact Relation.EqvGen.refl _
  · have heq := actual.unaligned_selected_edge B (Bool.eq_false_iff.mpr hal) e selected
    have hglobal := congrArg (Fin.castAdd G.n) heq
    change numericGlobalState actual _=numericGlobalState actual _ at hglobal
    rw [hglobal]
    exact Relation.EqvGen.refl _

 theorem numericSelectedStep_globalRecords (W : ℝ) {u v : Fin prep.special.size}
    (step : numericBlockSelectedStep (stars:=stars) (· < W) u v) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (numericGlobalState actual u) (numericGlobalState actual v) := by
  obtain ⟨B,i,j,e,he,hs,hu,hv,hw⟩ := step
  have selected : e∈(stars.trees B).selection.selected := by
    rw [←List.mem_toFinset,(stars.trees B).selection.selected_spec]
    exact he
  have h := numericSelectedEdge_globalRecords actual cuts hcuts W B e selected hw
  rw [←hu,←hv]
  rcases hs with ⟨hi,hj⟩|⟨hj,hi⟩
  · simpa only [hi,hj] using h
  · exact Relation.EqvGen.symm _ _ (by simpa only [hi,hj] using h)

 theorem numericSelectedPath_globalRecords (W : ℝ) {u v : Fin prep.special.size}
    (path : Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) (· < W)) u v) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (numericGlobalState actual u) (numericGlobalState actual v) := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (numericSelectedStep_globalRecords actual cuts hcuts W step)

end SSSP.Outer
