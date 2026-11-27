import SSSP.Outer.StoredNumericForestReference
import SSSP.Outer.StoredNumericMSTThresholdConnectivity
import SSSP.Outer.OuterGlobalJoinProjection

/-! Every numeric selected-tree path has a path in the reference contracted
global records at the same original strict weight threshold. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest numericForestPaperParts
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (paper : OuterGlobalTerminals prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

noncomputable def paperGlobalState (u : Fin prep.special.size) : Fin (paper.partition.size+G.n) :=
  outerGlobalJoinIndex paper (.inl (prep.special.index.symm u))

 theorem paperSelectedStep_globalRecords (W : ℝ) {u v : Fin prep.special.size}
    (step : paperBlockSelectedStep (prep:=prep) (· < W) u v) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildOuterGlobalEvents prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
        paper stars.values.threshold numericForestThreshold_correct cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (paperGlobalState paper u) (paperGlobalState paper v) := by
  obtain ⟨x,y,w,hu,hv,⟨B,e,he,hw,hs⟩,hW⟩ := step
  have selected : e∈(paper.trees B).selected := by
    rw [←List.mem_toFinset,(paper.trees B).selected_spec,(paper.trees B).tree_eq]
    exact he
  have edgeBelow : (blockMultigraph (outerRadialParams D cert hmst) B).w e<W := hw.trans_lt hW
  have h := outerGlobalBlockRecord_step paper stars.values.threshold numericForestThreshold_correct cuts hcuts W B e selected edgeBelow
  unfold paperGlobalState
  rw [hu,hv,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases hs with ⟨hx,hy⟩|⟨hy,hx⟩
  · simpa only [hx,hy] using h
  · exact Relation.EqvGen.symm _ _ (by simpa only [hx,hy] using h)

 theorem numericSelectedPath_paperRecords (W : ℝ) {u v : Fin prep.special.size}
    (path : Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) (· < W)) u v) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildOuterGlobalEvents prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
        paper stars.values.threshold numericForestThreshold_correct cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (paperGlobalState paper u) (paperGlobalState paper v) := by
  have hpath := (numericBlockSelectedConnected_iff prelude (· < W) (fun hab hlt =>hab.trans_lt hlt) u v).mp path
  clear path
  induction hpath with
  | refl => exact Relation.EqvGen.refl _
  | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (paperSelectedStep_globalRecords paper cuts hcuts W step)

end SSSP.Outer
