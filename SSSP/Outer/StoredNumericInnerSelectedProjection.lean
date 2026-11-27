import SSSP.Outer.StoredNumericInnerThresholdSources
import SSSP.Outer.StoredNumericInnerEventMembership
import SSSP.Outer.StoredNumericInnerBlockGroups
import SSSP.Primitives.MSTSelectionLength
import SSSP.Primitives.KruskalRecordConnectivity

/-! Project selected numeric block-tree paths through the actual cutoff parts
into the actual rounded inner-record graph, at every real threshold. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert}
 {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
 {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

noncomputable def numericInnerPredicateAt (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (W w : ℝ) : Prop :=
 numericInnerWeightPredicate (prelude:=prelude) B hns
  (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val.length W w

theorem numericInnerPredicateAt_down (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (W : ℝ)
 {x y : ℝ} (hxy : x≤y) (hy : numericInnerPredicateAt prelude parts B hns W y) :
 numericInnerPredicateAt prelude parts B hns W x := numericInnerWeightPredicate_down _ _ _ _ hxy hy

namespace StoredNumericInnerForest
variable {prelude parts} (out : StoredNumericInnerForest prelude parts)

theorem selected_edge_threshold (B : Fin stars.blocks.size)
 (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc)
 (W : ℝ) (e : Fin (stars.trees B).data.graph.m) (selected : e∈(stars.trees B).selection.selected)
 (hp : numericInnerPredicateAt prelude parts B hns W ((stars.trees B).data.graph.w e)) :
 Relation.EqvGen (thresholdRecordEdge out.records W)
  (parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e)))
  (parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e))) := by
 by_cases above : prelude.cutoff B≤(stars.trees B).data.graph.w e
 · obtain ⟨source,hs,hsource⟩ := numericInnerSource_by_edge (parts:=parts) B e selected above
   obtain ⟨event,he,hcache,horiginal⟩ := out.original_present_with_cache B hal hns source hs
   have policy := buildNumericInnerBlock_weight_policy B hal hns event hcache W
   have hweight : source.weight=(stars.trees B).data.graph.w e := source.weight_eq.trans (congrArg (stars.trees B).data.graph.w hsource)
   have hpred : numericInnerWeightPredicate (prelude:=prelude) B hns
    (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h=>h)).val.length
    W event.original.2.weight := by
     rw [horiginal]
     change numericInnerPredicateAt prelude parts B hns W source.weight
     exact hweight.symm ▸hp
   have hlower : event.lower≤W := policy.mpr hpred
   apply Relation.EqvGen.rel
   refine ⟨event.lower,?_,hlower⟩
   rw [out.records_eq]
   refine List.mem_map.mpr ⟨event,he,?_⟩
   change (event.original.2.sourcePart,event.original.2.targetPart,event.lower)=_
   rw [horiginal]
   simp only [source.sourcePart_eq,source.targetPart_eq,source.source_eq,source.target_eq,hsource]
 · have heq := numericSelectedBelow_part_eq (parts:=parts) B e selected (lt_of_not_ge above)
   rw [heq]
   exact Relation.EqvGen.refl _

theorem selected_step_threshold (B : Fin stars.blocks.size)
 (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc) (W : ℝ)
 {u v : Fin prep.special.size}
 (step : numericBlockSelectedStep (stars:=stars) (numericInnerPredicateAt prelude parts B hns W) u v)
 (hu : stars.blocks.stateBlock u=B) :
 Relation.EqvGen (thresholdRecordEdge out.records W) (parts.components.part u) (parts.components.part v) := by
 obtain ⟨C,i,j,e,he,hedge,hi,hj,hp⟩ := step
 have hC : C=B := by
   have hs : stars.blocks.stateBlock ((stars.trees C).data.state i)=C := by
     rw [←stars.source.part_eq]
     exact (stars.trees C).data.state_part i
   exact hs.symm.trans ((congrArg stars.blocks.stateBlock hi).trans hu)
 subst C
 have hselected : e∈(stars.trees B).selection.selected := ((stars.trees B).selection.mem_selected e).mpr he
 have direct := out.selected_edge_threshold B hal hns W e hselected hp
 rcases hedge with ⟨hs,ht⟩|⟨hs,ht⟩
 · simpa only [hs,ht,hi,hj] using direct
 · exact Relation.EqvGen.symm _ _ (by simpa only [hs,ht,hi,hj] using direct)

theorem selected_path_threshold (B : Fin stars.blocks.size)
 (hal : prelude.alignment.alignment.aligned B=false) (hns : 2≤columns.counts B.castSucc) (W : ℝ)
 {u v : Fin prep.special.size} (hu : stars.blocks.stateBlock u=B)
 (path : Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars)
  (numericInnerPredicateAt prelude parts B hns W)) u v) :
 Relation.EqvGen (thresholdRecordEdge out.records W) (parts.components.part u) (parts.components.part v) := by
 have lift : ∀{v},Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars)
   (numericInnerPredicateAt prelude parts B hns W)) u v →
   stars.blocks.stateBlock v=B ∧Relation.EqvGen (thresholdRecordEdge out.records W) (parts.components.part u) (parts.components.part v) := by
   intro v hp
   induction hp with
   | refl =>exact ⟨hu,Relation.EqvGen.refl _⟩
   | tail hprev hstep ih =>
     refine ⟨(numericInnerSelectedStep_stable _ hstep).symm.trans ih.1,?_⟩
     exact Relation.EqvGen.trans _ _ _ ih.2 (out.selected_step_threshold B hal hns W hstep ih.1)
 exact (lift path).2
end StoredNumericInnerForest
end SSSP.Outer
