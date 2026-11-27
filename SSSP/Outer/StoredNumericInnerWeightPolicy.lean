import SSSP.Outer.StoredNumericInnerOrderSemantics
import SSSP.Local.AdaptiveInnerThreshold

/-! The actual adaptive event loop implements one downward predicate on the
original selected-edge weight, for every queried rounded threshold. -/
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
 {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
attribute [local irreducible] outerSeparateSteps

theorem tinyNumericInner_lower_original (B : Fin stars.blocks.size) (offset : ℕ) (previous : Option ℝ)
 (sources : List (StoredNumericSignificantEdge prelude parts B)) (hcap : offset+sources.length≤outerSeparateSteps D)
 (event : StoredNumericInnerEvent prelude parts)
 (he : event∈(enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val) :
 event.lower=event.original.2.weight := by
 have hk := congrArg (List.map Prod.snd) (enumerateTinyNumericInnerWithPrev_keys B offset previous sources hcap)
 have ho := congrArg (List.map (fun e =>e.2.weight))
   (enumerateTinyNumericInnerWithPrev_originals B offset previous sources hcap)
 simp only [List.map_map,Function.comp_def,equalWeightClassSpec_weights] at hk ho
 exact List.map_eq_map_iff.mp (hk.trans ho.symm) event he

noncomputable def numericInnerWeightPredicate (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (count : ℕ) (W w : ℝ) : Prop :=
 adaptiveInnerThreshold (prelude.cutoff B)
  (if count≤outerSeparateSteps D then none else some (buildSeparateNumericBlockGrid prelude B hns).val.grid) W w

theorem numericInnerWeightPredicate_down (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (count : ℕ) (W : ℝ)
 {x y : ℝ} (hxy : x≤y) (hy : numericInnerWeightPredicate (prelude:=prelude) B hns count W y) :
 numericInnerWeightPredicate (prelude:=prelude) B hns count W x :=
 adaptiveInnerThreshold_down _ _ _ hxy hy

theorem orderNumericInnerBlock_block (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (sources : List (StoredNumericSignificantEdge prelude parts B))
 (event : StoredNumericInnerEvent prelude parts) (he : event∈(orderNumericInnerBlock B hns sources).val.events) :
 event.original.1=B := by
 have hm : event.original∈((orderNumericInnerBlock B hns sources).val.events.map StoredNumericInnerEvent.original) :=
   List.mem_map.mpr ⟨event,he,rfl⟩
 have hp := (orderNumericInnerBlock B hns sources).val.originals_perm
 obtain ⟨source,hs,hsource⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
 exact (congrArg Sigma.fst hsource).symm

theorem orderNumericInnerBlock_weight_policy (B : Fin stars.blocks.size)
 (hns : 2≤columns.counts B.castSucc) (sources : List (StoredNumericSignificantEdge prelude parts B))
 (event : StoredNumericInnerEvent prelude parts) (he : event∈(orderNumericInnerBlock B hns sources).val.events)
 (W : ℝ) : event.lower≤W ↔numericInnerWeightPredicate (prelude:=prelude) B hns sources.length W event.original.2.weight := by
 have hB := orderNumericInnerBlock_block B hns sources event he
 have above : prelude.cutoff B≤event.original.2.weight :=
   (congrArg prelude.cutoff hB.symm).le.trans event.original.2.above
 unfold orderNumericInnerBlock at he
 simp only [Comp.emit_val] at he
 split at he
 · rename_i small
   have hs : sources.length≤outerSeparateSteps D := of_decide_eq_true small
   have hl := tinyNumericInner_lower_original B 0 none
     (SSSP.Routing.mergeSortComp (fun s : StoredNumericSignificantEdge prelude parts B =>s.weight) sources).val _ event he
   rw [hl]
   unfold numericInnerWeightPredicate
   rw [if_pos hs]
   exact (adaptiveInnerThreshold_exact _ _ _ above).symm
 · rename_i large
   have hs : ¬sources.length≤outerSeparateSteps D := fun h =>large (decide_eq_true h)
   change event∈(classifyGridNumericInnerList B hns (buildSeparateNumericBlockGrid prelude B hns).val sources).val at he
   rw [classifyGridNumericInnerList_val] at he
   obtain ⟨source,hsource,rfl⟩ := List.mem_map.mp he
   let grid := (buildSeparateNumericBlockGrid prelude B hns).val
   obtain ⟨i,_,hi⟩ := gridNumericInner_key_lower B hns grid source
   have hw := adaptiveInnerThreshold_grid (prelude.cutoff B) W source.weight grid.grid i
     source.above (by rw [←hi];exact (classifyGridNumericInner B hns grid source).val.lower_le)
     (by rw [←hi];exact (classifyGridNumericInner B hns grid source).val.upper_lt)
   unfold numericInnerWeightPredicate
   rw [if_neg hs]
   change (classifyGridNumericInner B hns grid source).val.lower≤W ↔_
   exact (Iff.of_eq (congrArg (fun x : ℝ =>x≤W) hi)).trans hw.symm
end SSSP.Outer
