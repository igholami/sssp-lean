import SSSP.Outer.StoredNumericGraftedQueryReference
import SSSP.Outer.StoredNumericGraftedOrder
import SSSP.Outer.StoredNumericStateSemantics
import SSSP.Local.ForestPairQueryTransfer

/-! The checked paper SCC argument certifies the actual numeric graft through
exact terminal queries and the actual augmented graph's SCC transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericGlobalEvents buildOuterGlobalEvents buildClassedJoinForest
  buildStoredNumericGlobalClassForest buildOuterGlobalClassForest buildOuterGraftedForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

 theorem numericGraftedForest_weighted_pair (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
    ∀actual : StoredNumericGraftedForest global,
      WeightedPairBottleneckSemantics prep.radial.state.graph actual.expansion.result.forest
        actual.expansion.result.height actual.stateLeaf := by
  let global := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
  let paperGlobal := numericForestPaperGlobal prelude parts cuts hcuts
  let reference := (buildOuterGraftedForest paperGlobal).val
  change ∀actual : StoredNumericGraftedForest global,_
  intro actual
  have paperPair := outerGraftedForest_weighted_pair_semantics
    (p:=prelude.paperPreparation) (index:=prep.special.index) (parts:=numericForestPaperParts prelude parts)
    stars.values.threshold numericForestThreshold_correct cuts hcuts hcomplete reference
  have onActual := paperPair.pullback_states (numericOuterStateEquiv prep) (numericOuterState_scc_iff prep)
  apply onActual.transfer_queries actual.expansion.result.forest actual.expansion.result.height actual.stateLeaf
  intro s t
  change forestBottleneckValue actual.expansion.result.forest actual.expansion.result.height actual.expansion.result.terminalLeaf
    (parts.components.part s) (parts.components.part t)=_
  have h := numericGraftedForest_query_eq prelude parts cuts hcuts actual reference
    (parts.components.part s) (parts.components.part t)
  change forestBottleneckValue actual.expansion.result.forest actual.expansion.result.height actual.expansion.result.terminalLeaf
    (parts.components.part s) (parts.components.part t)=
    forestBottleneckValue reference.expansion.result.forest reference.expansion.result.height reference.expansion.result.terminalLeaf
      (parts.components.part (prep.special.index ((outerStateEquiv D cert hmst).symm
        ((outerStateEquiv D cert hmst) (prep.special.index.symm s)))))
      (parts.components.part (prep.special.index ((outerStateEquiv D cert hmst).symm
        ((outerStateEquiv D cert hmst) (prep.special.index.symm t)))))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact h
end SSSP.Outer
