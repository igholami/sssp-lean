import SSSP.Outer.OuterPrunedInnerForest
import SSSP.Outer.OuterInnerForestCost
import SSSP.Outer.OuterGlobalTerminalCost

/-! Bounds for complete inner reconstruction, equal-height suppression and
terminal pruning, composed from the actual retained event stream. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

 theorem outerStoredPart_size_pos : 1 ≤ parts.size := by
  let v : Fin G.n := ⟨0,G.n_pos⟩
  let u := index (.ord ((outerRadialParams D cert hmst).inNativeState v))
  have h := (parts.part u).isLt
  omega

 theorem OuterInnerForest.records_length (out : OuterInnerForest p index parts trees) :
    out.records.length=out.stream.events.length := by
  rw [out.records_eq,List.length_map]
  exact out.ordered_perm.length_eq

 theorem buildOuterInnerStream_length_linear :
    (buildOuterInnerStream p index parts trees).val.events.length ≤ 4*G.n := by
  have h := buildOuterInnerStream_length p index parts trees
  rw [←List.ofFn_eq_map,List.sum_ofFn] at h
  exact h.trans (outerBlockSelections_selected_le trees)

 theorem buildOuterInnerStream_cost_linear :
    (buildOuterInnerStream p index parts trees).cost ≤
      (952+128*(Nat.clog 2 (outerSeparateSteps D+3)+1))*G.n := by
  have h := buildOuterInnerStream_cost p index parts trees
  rw [←List.ofFn_eq_map,List.sum_ofFn] at h
  have hs := outerBlockSelections_selected_le trees
  have hb := outer_numBlocks_le D cert hmst
  have hm := Nat.mul_le_mul_left (227+32*(Nat.clog 2 (outerSeparateSteps D+3)+1)) hs
  nlinarith

 theorem buildOuterPrunedInnerForest_cost (hn : 1 ≤ parts.size) :
    let stream := buildOuterInnerStream p index parts trees
    (buildOuterPrunedInnerForest p index parts trees).cost ≤
      stream.cost+2*(outerSeparateSteps D+1)+293*stream.val.events.length+
      3*parts.size*ufB1 parts.size+218*parts.size+6+
      1100*treeQueryOverhead*(parts.size+stream.val.events.length+1) := by
  dsimp only
  let run := buildOuterInnerForest p index parts trees
  let stream := buildOuterInnerStream p index parts trees
  have h := buildOuterInnerForest_cost p index parts trees hn
  have hp := pruneOuterInnerForest_cost p index parts trees run.val
  have hl : run.val.records.length=stream.val.events.length := OuterInnerForest.records_length p index parts trees run.val
  conv at hp => rhs;rw [hl]
  change run.cost ≤ stream.cost+2*(outerSeparateSteps D+1)+126*stream.val.events.length+
    3*parts.size*ufB1 parts.size+47*parts.size+1+
    1100*treeQueryOverhead*(parts.size+stream.val.events.length+1) at h
  unfold buildOuterPrunedInnerForest
  rw [Comp.bind_cost']
  change run.cost+(pruneOuterInnerForest p index parts trees run.val).cost ≤
    stream.cost+2*(outerSeparateSteps D+1)+293*stream.val.events.length+
      3*parts.size*ufB1 parts.size+218*parts.size+6+
      1100*treeQueryOverhead*(parts.size+stream.val.events.length+1)
  omega

end SSSP.Outer
