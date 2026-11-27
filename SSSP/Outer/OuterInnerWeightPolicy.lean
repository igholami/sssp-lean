import SSSP.Outer.OuterInnerOrderSemantics
import SSSP.Local.AdaptiveInnerThreshold

/-! The paper-reference adaptive event loop has the same original-weight
predicate specification as the actual numeric implementation. -/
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
 {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst≃Fin n}
 {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
 {trees : OuterBlockSelections D cert hmst}
attribute [local irreducible] outerSeparateSteps

theorem tinyOuterInner_lower_original (B : Fin (outerRadialParams D cert hmst).numBlocks) (offset : ℕ) (previous : Option ℝ)
 (sources : List (OuterInnerSource p index parts trees B)) (hcap : offset+sources.length≤outerSeparateSteps D)
 (event : OuterInnerEvent p index parts trees)
 (he : event∈(enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val) :
 event.lower=event.original.2.weight := by
 have hk := congrArg (List.map Prod.snd) (enumerateTinyOuterInnerWithPrev_keys B offset previous sources hcap)
 have ho := congrArg (List.map (fun e =>e.2.weight))
   (enumerateTinyOuterInnerWithPrev_originals B offset previous sources hcap)
 simp only [List.map_map,Function.comp_def,equalWeightClassSpec_weights] at hk ho
 exact List.map_eq_map_iff.mp (hk.trans ho.symm) event he

noncomputable def outerInnerWeightPredicate (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (count : ℕ) (W w : ℝ) : Prop :=
 adaptiveInnerThreshold (p.inputs.cutoff B)
  (if count≤outerSeparateSteps D then none else some (buildSeparateOuterBlockGrid p B hns).val.grid) W w

theorem outerInnerWeightPredicate_down (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (count : ℕ) (W : ℝ)
 {x y : ℝ} (hxy : x≤y) (hy : outerInnerWeightPredicate (p:=p) B hns count W y) :
 outerInnerWeightPredicate (p:=p) B hns count W x :=
 adaptiveInnerThreshold_down _ _ _ hxy hy

theorem orderOuterInnerBlock_block (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (sources : List (OuterInnerSource p index parts trees B))
 (event : OuterInnerEvent p index parts trees) (he : event∈(orderOuterInnerBlock B hns sources).val.events) :
 event.original.1=B := by
 have hm : event.original∈((orderOuterInnerBlock B hns sources).val.events.map OuterInnerEvent.original) :=
   List.mem_map.mpr ⟨event,he,rfl⟩
 have hp := (orderOuterInnerBlock B hns sources).val.originals_perm
 obtain ⟨source,hs,hsource⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
 exact (congrArg Sigma.fst hsource).symm

theorem orderOuterInnerBlock_weight_policy (B : Fin (outerRadialParams D cert hmst).numBlocks)
 (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (sources : List (OuterInnerSource p index parts trees B))
 (event : OuterInnerEvent p index parts trees) (he : event∈(orderOuterInnerBlock B hns sources).val.events)
 (W : ℝ) : event.lower≤W ↔outerInnerWeightPredicate (p:=p) B hns sources.length W event.original.2.weight := by
 have hB := orderOuterInnerBlock_block B hns sources event he
 have above : p.inputs.cutoff B≤event.original.2.weight :=
   (congrArg p.inputs.cutoff hB.symm).le.trans event.original.2.above
 unfold orderOuterInnerBlock at he
 simp only [Comp.emit_val] at he
 split at he
 · rename_i small
   have hs : sources.length≤outerSeparateSteps D := of_decide_eq_true small
   have hl := tinyOuterInner_lower_original B 0 none
     (SSSP.Routing.mergeSortComp (fun s : OuterInnerSource p index parts trees B =>s.weight) sources).val _ event he
   rw [hl]
   unfold outerInnerWeightPredicate
   rw [if_pos hs]
   exact (adaptiveInnerThreshold_exact _ _ _ above).symm
 · rename_i large
   have hs : ¬sources.length≤outerSeparateSteps D := fun h =>large (decide_eq_true h)
   change event∈(classifyGridOuterInnerList B hns (buildSeparateOuterBlockGrid p B hns).val sources).val at he
   rw [classifyGridOuterInnerList_val] at he
   obtain ⟨source,hsource,rfl⟩ := List.mem_map.mp he
   let grid := (buildSeparateOuterBlockGrid p B hns).val
   obtain ⟨i,_,hi⟩ := gridOuterInner_key_lower B hns grid source
   have hw := adaptiveInnerThreshold_grid (p.inputs.cutoff B) W source.weight grid.grid i
     source.above (by rw [←hi];exact (classifyGridOuterInner B hns grid source).val.lower_le)
     (by rw [←hi];exact (classifyGridOuterInner B hns grid source).val.upper_lt)
   unfold outerInnerWeightPredicate
   rw [if_neg hs]
   change (classifyGridOuterInner B hns grid source).val.lower≤W ↔_
   exact (Iff.of_eq (congrArg (fun x : ℝ =>x≤W) hi)).trans hw.symm
end SSSP.Outer
