import SSSP.Outer.StoredNumericInnerThresholdSources
import SSSP.Outer.StoredNumericInnerBlockGroups
import SSSP.Primitives.KruskalRecordConnectivity

/-! Project canonical selected-tree replacement paths through the retained
paper-part IDs into the reference rounded inner-record graph. -/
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
 (paperParts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst prelude.paperPreparation.inputs) prep.special.index)
 (trees : OuterBlockSelections D cert hmst)

noncomputable def outerInnerPredicateAt (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (W w : ℝ) : Prop :=
 outerInnerWeightPredicate (p:=prelude.paperPreparation) B hns
  (readOuterInnerSources prelude.paperPreparation prep.special.index paperParts trees B hal hns
   (trees B).selected (fun _ h=>h)).val.length W w

theorem outerInnerPredicateAt_down (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (W : ℝ)
 {x y : ℝ} (hxy : x≤y) (hy : outerInnerPredicateAt prelude paperParts trees B hal hns W y) :
 outerInnerPredicateAt prelude paperParts trees B hal hns W x := outerInnerWeightPredicate_down _ _ _ _ hxy hy

namespace OuterInnerForest
variable {prelude paperParts trees}
 (out : OuterInnerForest prelude.paperPreparation prep.special.index paperParts trees)

theorem paper_selected_edge_threshold (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
 (W : ℝ) (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) (selected : e∈(trees B).selected)
 (hp : outerInnerPredicateAt prelude paperParts trees B hal hns W ((blockMultigraph (outerRadialParams D cert hmst) B).w e)) :
 Relation.EqvGen (thresholdRecordEdge out.records W)
  (outerBlockPart prelude.paperPreparation prep.special.index paperParts B ((blockMultigraph _ B).u e))
  (outerBlockPart prelude.paperPreparation prep.special.index paperParts B ((blockMultigraph _ B).v e)) := by
 by_cases above : prelude.paperPreparation.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
 · obtain ⟨source,hs,hsource⟩ := outerInnerSource_by_edge (paperParts:=paperParts) B hal hns e selected above
   obtain ⟨event,he,hcache,horiginal⟩ := out.original_present_with_cache B hal hns source hs
   have policy := buildOuterInnerBlock_weight_policy B hal hns event hcache W
   have hweight : source.weight=(blockMultigraph (outerRadialParams D cert hmst) B).w e :=
     source.weight_eq.trans (congrArg (blockMultigraph (outerRadialParams D cert hmst) B).w hsource)
   have hpred : outerInnerWeightPredicate (p:=prelude.paperPreparation) B hns
    (readOuterInnerSources prelude.paperPreparation prep.special.index paperParts trees B hal hns
     (trees B).selected (fun _ h=>h)).val.length W event.original.2.weight := by
     rw [horiginal]
     change outerInnerPredicateAt prelude paperParts trees B hal hns W source.weight
     exact hweight.symm ▸hp
   apply Relation.EqvGen.rel
   refine ⟨event.lower,?_,policy.mpr hpred⟩
   rw [out.records_eq]
   refine List.mem_map.mpr ⟨event,he,?_⟩
   change (event.original.2.source,event.original.2.target,event.lower)=_
   rw [horiginal]
   simp only [source.source_eq,source.target_eq,hsource]
 · have heq := outerSelectedBelow_part_eq prelude.paperPreparation prep.special.index paperParts trees B hns e selected (lt_of_not_ge above)
   rw [heq]
   exact Relation.EqvGen.refl _

theorem paper_selected_step_threshold (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (W : ℝ)
 {u v : Fin prep.special.size}
 (step : paperBlockSelectedStep (prep:=prep) (outerInnerPredicateAt prelude paperParts trees B hal hns W) u v)
 (hu : stars.blocks.stateBlock u=prelude.paperBlock B) :
 Relation.EqvGen (thresholdRecordEdge out.records W) (paperParts.part u) (paperParts.part v) := by
 obtain ⟨x,y,w,hx,hy,hedge,hp⟩ := step
 obtain ⟨C,e,he,hweight,hor⟩ := hedge
 have hxC : (outerRadialParams D cert hmst).blockOf x=C := by
   rcases hor with ⟨hs,ht⟩|⟨hs,ht⟩
   · rw [←hs];exact (blockStateEquiv _ C ((blockMultigraph _ C).u e)).property
   · rw [←ht];exact (blockStateEquiv _ C ((blockMultigraph _ C).v e)).property
 have hC : C=B := by
   apply numericInner_paperBlock_injective prelude
   exact (congrArg prelude.paperBlock hxC).symm.trans
    ((numericInner_ordinary_stateBlock prelude x).trans ((congrArg stars.blocks.stateBlock hx).symm.trans hu))
 clear hxC
 subst C
 have hselected : e∈(trees B).selected := by
   apply List.mem_toFinset.mp
   rw [(trees B).selected_spec,(trees B).tree_eq]
   exact he
 have direct := out.paper_selected_edge_threshold B hal hns W e hselected (hweight.symm ▸hp)
 rcases hor with ⟨hs,ht⟩|⟨hs,ht⟩
 · simpa only [outerBlockPart,hs,ht,←hx,←hy] using direct
 · exact Relation.EqvGen.symm _ _ (by simpa only [outerBlockPart,hs,ht,←hx,←hy] using direct)

theorem paper_selected_path_threshold (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hal : prelude.paperPreparation.inputs.aligned B=false)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (W : ℝ)
 {u v : Fin prep.special.size} (hu : stars.blocks.stateBlock u=prelude.paperBlock B)
 (path : Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep)
  (outerInnerPredicateAt prelude paperParts trees B hal hns W)) u v) :
 Relation.EqvGen (thresholdRecordEdge out.records W) (paperParts.part u) (paperParts.part v) := by
 have lift : ∀{v},Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep)
   (outerInnerPredicateAt prelude paperParts trees B hal hns W)) u v →
   stars.blocks.stateBlock v=prelude.paperBlock B ∧
    Relation.EqvGen (thresholdRecordEdge out.records W) (paperParts.part u) (paperParts.part v) := by
   intro v hp
   induction hp with
   | refl =>exact ⟨hu,Relation.EqvGen.refl _⟩
   | tail hprev hstep ih =>
     refine ⟨(paperInnerSelectedStep_stable prelude _ hstep).symm.trans ih.1,?_⟩
     exact Relation.EqvGen.trans _ _ _ ih.2 (out.paper_selected_step_threshold B hal hns W hstep ih.1)
 exact (lift path).2
end OuterInnerForest
end SSSP.Outer
