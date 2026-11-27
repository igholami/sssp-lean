import SSSP.Outer.StoredNumericInnerSelectedProjection
import SSSP.Outer.StoredPaperInnerSelectedProjection
import SSSP.Outer.StoredNumericInnerPolicyAgreement
import SSSP.Outer.StoredNumericForestReference
import SSSP.Outer.StoredNumericInnerBlockGroups
import SSSP.Primitives.KruskalRecordConnectivity

/-! Threshold connectivity for the inner construction in `outer.tex`,
Numerical Scales and Atom Substitution. Contracting edges below the cutoff
turns them into loops; above the cutoff the actual and reference classifiers
have the same downward weight predicate. MST threshold replacement therefore
transports every rounded edge to a rounded path in the other construction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base)


theorem numericInnerPredicateAt_agrees (parts : StoredNumericPartData prelude)
 (paperParts : StoredOuterPartPartition
  (mkOuterGridCtxOf D cert hmst prelude.paperPreparation.inputs) prep.special.index)
 (trees : OuterBlockSelections D cert hmst)
 (B : Fin (outerRadialParams D cert hmst).numBlocks) (C : Fin stars.blocks.size)
 (hC : C=prelude.paperBlock B)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (hnumeric : 2≤columns.counts C.castSucc) (W w : ℝ) :
 numericInnerPredicateAt prelude parts C hnumeric W w ↔
 outerInnerPredicateAt prelude paperParts trees B hal hns W w := by
 subst C
 exact numericInnerWeightPredicate_agrees prelude parts paperParts trees B hal hns hnumeric W w

theorem numericInnerRecord_to_paper (parts : StoredNumericPartData prelude)
 (trees : OuterBlockSelections D cert hmst)
 (actual : StoredNumericInnerForest prelude parts)
 (paper : OuterInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) trees)
 (W : ℝ) {u v : Fin parts.components.size}
 (edge : thresholdRecordEdge actual.records W u v) :
 Relation.EqvGen (thresholdRecordEdge paper.records W) u v := by
 obtain ⟨w,hm,hw⟩ := edge
 rw [actual.records_eq] at hm
 obtain ⟨event,he,heq⟩ := List.mem_map.mp hm
 have hes := actual.ordered_perm.mem_iff.mp he
 have hal := actual.stream.unaligned event hes
 have hns := numericBlockEdge_count_two (prelude:=prelude) event.original.1 event.original.2.edge
 have hcache := actual.stream.member_cache event hes
 rw [actual.stream.cache_eq] at hcache
 have policy := buildNumericInnerBlock_weight_policy event.original.1 hal hns event hcache W
 have lower : event.lower≤W := by
  have hh := congrArg (fun r =>r.2.2) heq
  change event.lower=w at hh
  exact hh.symm ▸hw
 have hp := policy.mp lower
 obtain ⟨B,x,y,e,hB,hx,hy,hxB,hyB,ha,hh⟩ :=
  numericBlockEdge_geometry prelude event.original.1 event.original.2.edge
 have hnsPaper : 2≤blockSize (outerRadialParams D cert hmst) B := by
  rw [hB,prelude.paperCount] at hns
  exact hns
 have halPaper : prelude.paperPreparation.inputs.aligned B=false := by
  change prelude.alignment.alignment.aligned (prelude.paperBlock B)=false
  exact hB ▸hal
 have hpPaper := (numericInnerPredicateAt_agrees prelude parts
  (numericForestPaperParts prelude parts) trees B event.original.1 hB halPaper hnsPaper hns W
  event.original.2.weight).mp hp
 have hstep : numericBlockSelectedStep (stars:=stars)
  (outerInnerPredicateAt prelude (numericForestPaperParts prelude parts) trees B halPaper hnsPaper W)
   event.original.2.source event.original.2.target := by
  refine ⟨event.original.1,_,_,event.original.2.edge,?_,Or.inl ⟨rfl,rfl⟩,
   event.original.2.source_eq.symm,event.original.2.target_eq.symm,?_⟩
  · exact ((stars.trees event.original.1).selection.mem_selected _).mp event.original.2.selected
  · exact event.original.2.weight_eq ▸hpPaper
 have path := (numericBlockSelectedConnected_iff prelude _
  (outerInnerPredicateAt_down prelude (numericForestPaperParts prelude parts) trees B halPaper hnsPaper W)
  _ _).mp (Relation.ReflTransGen.single hstep)
 have hu : stars.blocks.stateBlock event.original.2.source=prelude.paperBlock B := by
  rw [event.original.2.source_eq,←stars.source.part_eq]
  exact ((stars.trees event.original.1).data.state_part _).trans hB
 have result := paper.paper_selected_path_threshold B halPaper hnsPaper W hu path
 have hs := congrArg (fun r=>r.1) heq
 have ht := congrArg (fun r=>r.2.1) heq
 change event.original.2.sourcePart=u at hs
 change event.original.2.targetPart=v at ht
 change Relation.EqvGen (thresholdRecordEdge paper.records W)
  (parts.components.part event.original.2.source) (parts.components.part event.original.2.target) at result
 rw [←event.original.2.sourcePart_eq,←event.original.2.targetPart_eq,hs,ht] at result
 exact result

theorem paperInnerRecord_to_numeric (parts : StoredNumericPartData prelude)
 (terminals : OuterGlobalTerminals prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts))
 (actual : StoredNumericInnerForest prelude parts)
 (paper : OuterInnerForest prelude.paperPreparation prep.special.index
  (numericForestPaperParts prelude parts) terminals.trees)
 (W : ℝ) {u v : Fin parts.components.size}
 (edge : thresholdRecordEdge paper.records W u v) :
 Relation.EqvGen (thresholdRecordEdge actual.records W) u v := by
 obtain ⟨w,hm,hw⟩ := edge
 rw [paper.records_eq] at hm
 obtain ⟨event,he,heq⟩ := List.mem_map.mp hm
 have hes := paper.ordered_perm.mem_iff.mp he
 have hal := event.original.2.unaligned
 have selected : event.original.2.edge∈(blockMST (outerRadialParams D cert hmst) event.original.1).edges := by
  have hs := event.original.2.selected
  rw [←List.mem_toFinset,(terminals.trees event.original.1).selected_spec,
   (terminals.trees event.original.1).tree_eq] at hs
  exact hs
 have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst)
  event.original.1 event.original.2.edge selected
 have hcache := OuterInnerStream.member_cache terminals paper.stream event hes
 rw [paper.stream.cache_eq] at hcache
 have policy := buildOuterInnerBlock_weight_policy event.original.1 hal hns event hcache W
 have lower : event.lower≤W := by
  have hh := congrArg (fun r=>r.2.2) heq
  change event.lower=w at hh
  exact hh.symm ▸hw
 have hp := policy.mp lower
 have hnumeric : 2≤columns.counts (prelude.paperBlock event.original.1).castSucc := by
  rw [prelude.paperCount]
  exact hns
 have halNumeric : prelude.alignment.alignment.aligned (prelude.paperBlock event.original.1)=false := hal
 have hpNumeric := (numericInnerPredicateAt_agrees prelude parts
  (numericForestPaperParts prelude parts) terminals.trees event.original.1
  (prelude.paperBlock event.original.1) rfl hal hns hnumeric W event.original.2.weight).mpr hp
 let x := (blockStateEquiv (outerRadialParams D cert hmst) event.original.1
  ((blockMultigraph _ event.original.1).u event.original.2.edge)).val
 let y := (blockStateEquiv (outerRadialParams D cert hmst) event.original.1
  ((blockMultigraph _ event.original.1).v event.original.2.edge)).val
 have hstep : paperBlockSelectedStep (prep:=prep)
  (numericInnerPredicateAt prelude parts (prelude.paperBlock event.original.1) hnumeric W)
   (prep.special.index (.ord x)) (prep.special.index (.ord y)) := by
  refine ⟨x,y,event.original.2.weight,rfl,rfl,?_,hpNumeric⟩
  exact ⟨event.original.1,event.original.2.edge,selected,event.original.2.weight_eq.symm,
   Or.inl ⟨rfl,rfl⟩⟩
 have path := (numericBlockSelectedConnected_iff prelude _
  (numericInnerPredicateAt_down prelude parts (prelude.paperBlock event.original.1) hnumeric W)
  _ _).mpr (Relation.ReflTransGen.single hstep)
 have hu : stars.blocks.stateBlock (prep.special.index (.ord x))=prelude.paperBlock event.original.1 := by
  rw [←numericInner_ordinary_stateBlock prelude x]
  exact congrArg prelude.paperBlock (blockStateEquiv (outerRadialParams D cert hmst)
   event.original.1 ((blockMultigraph _ event.original.1).u event.original.2.edge)).property
 have result := actual.selected_path_threshold (prelude.paperBlock event.original.1)
  halNumeric hnumeric W hu path
 have hs := congrArg (fun r=>r.1) heq
 have ht := congrArg (fun r=>r.2.1) heq
 change event.original.2.source=u at hs
 change event.original.2.target=v at ht
 have hsPart : parts.components.part (prep.special.index (.ord x))=u := by
  exact event.original.2.source_eq.symm.trans hs
 have htPart : parts.components.part (prep.special.index (.ord y))=v := by
  exact event.original.2.target_eq.symm.trans ht
 rw [hsPart,htPart] at result
 exact result
end SSSP.Outer
