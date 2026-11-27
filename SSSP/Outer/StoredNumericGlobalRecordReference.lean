import SSSP.Outer.StoredNumericGlobalVertexReference
import SSSP.Outer.StoredNumericPaperGlobalSteps
import SSSP.Outer.StoredNumericSelectedGlobalSteps
import SSSP.Primitives.WeightedRecordPathMap
import SSSP.Local.ClassedJoinForestPathExt

/-! Original record paths of the numeric and reference global streams coincide
under the erased component-ID equivalence. MST edge sets need not agree. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildStoredNumericGlobalEvents buildOuterGlobalEvents
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (actual : StoredNumericGlobalTerminals prelude parts)
  (paper : OuterGlobalTerminals prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

noncomputable abbrev numericGlobalRecordList :=
  (buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val.map ClassifiedJoinRecord.original
noncomputable abbrev paperGlobalRecordList :=
  (buildOuterGlobalEvents prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
    paper stars.values.threshold numericForestThreshold_correct cuts hcuts).val.map ClassifiedJoinRecord.original

private theorem paperGlobalState_eq (v : Fin prep.special.size) :
    paperGlobalState paper v=Fin.castAdd G.n (paper.stateTerminal v) := by
  simp only [paperGlobalState,outerGlobalJoinIndex,Equiv.apply_symm_apply]

 theorem numericGlobalRecord_paperPath (W : ℝ) (r : WeightedMergeRecord (actual.partition.size+G.n))
    (member : r∈numericGlobalRecordList actual cuts hcuts) (below : r.2.2<W) :
    Relation.EqvGen (strictWeightedRecordEdge (paperGlobalRecordList paper cuts hcuts) W)
      (numericGlobalVertexEquiv actual paper r.1) (numericGlobalVertexEquiv actual paper r.2.1) := by
  rw [numericGlobalRecordList,buildStoredNumericGlobalEvents_originals] at member
  obtain ⟨raw,hm,rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp hm with hpref|blocks
  · have canonicalMember : relabelNumericRecord (outerTerminalEndpoint paper) raw∈paperGlobalRecordList paper cuts hcuts := by
      rw [paperGlobalRecordList,buildOuterGlobalEvents_originals]
      exact List.mem_map.mpr ⟨raw,List.mem_append_left _ hpref,rfl⟩
    change Relation.EqvGen _
      (numericGlobalVertexEquiv actual paper (numericTerminalEndpoint actual raw.1))
      (numericGlobalVertexEquiv actual paper (numericTerminalEndpoint actual raw.2.1))
    rw [numericGlobalVertexEquiv_endpoint,numericGlobalVertexEquiv_endpoint]
    exact Relation.EqvGen.rel _ _ ⟨raw.2.2,canonicalMember,below⟩
  · obtain ⟨B,hB,hm⟩ := List.mem_flatMap.mp blocks
    split at hm
    · obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hm
      have selected : source.edge∈(stars.trees B).selection.tree.edges := by
        have he := source.selected
        rw [←List.mem_toFinset,(stars.trees B).selection.selected_spec] at he
        exact he
      have step : numericBlockSelectedStep (stars:=stars) (· < W) source.source source.target :=
        ⟨B,_,_,source.edge,selected,Or.inl ⟨rfl,rfl⟩,source.source_eq.symm,source.target_eq.symm,
          source.weight_eq ▸ below⟩
      have h := numericSelectedPath_paperRecords paper cuts hcuts W (Relation.ReflTransGen.single step)
      change Relation.EqvGen _
        (numericGlobalVertexEquiv actual paper (numericTerminalEndpoint actual (Fin.castAdd G.n source.source)))
        (numericGlobalVertexEquiv actual paper (numericTerminalEndpoint actual (Fin.castAdd G.n source.target)))
      rw [numericGlobalVertexEquiv_endpoint,numericGlobalVertexEquiv_endpoint,outerTerminalEndpoint_state,outerTerminalEndpoint_state]
      simpa only [paperGlobalState_eq] using h
    · simp only [List.not_mem_nil] at hm

private theorem numericGlobalVertexEquiv_inverse_endpoint (v : Fin (prep.special.size+G.n)) :
    (numericGlobalVertexEquiv actual paper).symm (outerTerminalEndpoint paper v)=numericTerminalEndpoint actual v := by
  rw [←numericGlobalVertexEquiv_endpoint actual paper v,Equiv.symm_apply_apply]

 theorem paperGlobalRecord_numericPath (W : ℝ) (r : WeightedMergeRecord (paper.partition.size+G.n))
    (member : r∈paperGlobalRecordList paper cuts hcuts) (below : r.2.2<W) :
    Relation.EqvGen (strictWeightedRecordEdge (numericGlobalRecordList actual cuts hcuts) W)
      ((numericGlobalVertexEquiv actual paper).symm r.1) ((numericGlobalVertexEquiv actual paper).symm r.2.1) := by
  rw [paperGlobalRecordList,buildOuterGlobalEvents_originals] at member
  obtain ⟨raw,hm,rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp hm with hpref|blocks
  · have actualMember : relabelNumericRecord (numericTerminalEndpoint actual) raw∈numericGlobalRecordList actual cuts hcuts := by
      rw [numericGlobalRecordList,buildStoredNumericGlobalEvents_originals]
      exact List.mem_map.mpr ⟨raw,List.mem_append_left _ hpref,rfl⟩
    change Relation.EqvGen _
      ((numericGlobalVertexEquiv actual paper).symm (outerTerminalEndpoint paper raw.1))
      ((numericGlobalVertexEquiv actual paper).symm (outerTerminalEndpoint paper raw.2.1))
    rw [numericGlobalVertexEquiv_inverse_endpoint,numericGlobalVertexEquiv_inverse_endpoint]
    exact Relation.EqvGen.rel _ _ ⟨raw.2.2,actualMember,below⟩
  · obtain ⟨B,hB,hm⟩ := List.mem_flatMap.mp blocks
    split at hm
    · obtain ⟨e,he,heraw⟩ := List.mem_filterMap.mp hm
      by_cases above : prelude.paperPreparation.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
      · simp only [outerBlockEventAbove,above,ite_true,Option.some.injEq] at heraw
        subst raw
        have canonical : e∈(blockMST (outerRadialParams D cert hmst) B).edges := by
          rw [←List.mem_toFinset,(paper.trees B).selected_spec,(paper.trees B).tree_eq] at he
          exact he
        let x := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).u e)).val
        let y := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).v e)).val
        let w := (blockMultigraph (outerRadialParams D cert hmst) B).w e
        have hw : w<W := below
        have step : paperBlockSelectedStep (prep:=prep) (· < W)
            (prep.special.index (.ord x)) (prep.special.index (.ord y)) :=
          ⟨x,y,w,rfl,rfl,⟨B,e,canonical,rfl,Or.inl ⟨rfl,rfl⟩⟩,hw⟩
        have path := (numericBlockSelectedConnected_iff prelude (· < W) (fun hab hlt =>hab.trans_lt hlt) _ _).mpr
          (Relation.ReflTransGen.single step)
        have h := numericSelectedPath_globalRecords actual cuts hcuts W path
        change Relation.EqvGen _
          ((numericGlobalVertexEquiv actual paper).symm (outerTerminalEndpoint paper (Fin.castAdd G.n (prep.special.index (.ord x)))))
          ((numericGlobalVertexEquiv actual paper).symm (outerTerminalEndpoint paper (Fin.castAdd G.n (prep.special.index (.ord y)))))
        rw [numericGlobalVertexEquiv_inverse_endpoint,numericGlobalVertexEquiv_inverse_endpoint,
          numericTerminalEndpoint_state,numericTerminalEndpoint_state]
        exact h
      · simp only [outerBlockEventAbove,above,ite_false] at heraw
        cases heraw
    · simp only [List.not_mem_nil] at hm

 theorem numericGlobalRecord_paths_iff (W : ℝ) (u v : Fin (actual.partition.size+G.n)) :
    Relation.EqvGen (strictWeightedRecordEdge (numericGlobalRecordList actual cuts hcuts) W) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge (paperGlobalRecordList paper cuts hcuts) W)
        (numericGlobalVertexEquiv actual paper u) (numericGlobalVertexEquiv actual paper v) := by
  constructor
  · exact strictWeightedRecordPaths_map _ _ _ W (numericGlobalRecord_paperPath actual paper cuts hcuts W)
  · intro path
    have h := strictWeightedRecordPaths_map _ _ _ W (paperGlobalRecord_numericPath actual paper cuts hcuts W) path
    simpa only [Equiv.symm_apply_apply] using h

 theorem numericGlobalClassForest_query_eq (u v : Fin (actual.partition.size+G.n)) :
    ((buildClassedJoinForest (buildStoredNumericGlobalEvents prelude parts actual cuts hcuts).val).val.index.query u v).val=
      ((buildClassedJoinForest (buildOuterGlobalEvents prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
        paper stars.values.threshold numericForestThreshold_correct cuts hcuts).val).val.index.query
        (numericGlobalVertexEquiv actual paper u) (numericGlobalVertexEquiv actual paper v)).val := by
  apply buildClassedJoinForest_query_eq_of_original_paths
  intro W hW
  exact numericGlobalRecord_paths_iff actual paper cuts hcuts W u v

end SSSP.Outer
