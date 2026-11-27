import SSSP.Outer.StoredNumericGraftedBottleneckCases
import SSSP.Outer.StoredNumericGlobalForestReference
import SSSP.Outer.StoredNumericInnerQueryReference

/-! The paper's compact-union decomposition gives identical terminal queries
for the returned numeric graft. The proof uses exact inner/global paths,
without comparing reconstruction node IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericGlobalEvents buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

 theorem numericGraftedForest_query_eq :
    let actualGlobal := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
    let paperGlobal := numericForestPaperGlobal prelude parts cuts hcuts
    ∀(actual : StoredNumericGraftedForest actualGlobal) (paper : OuterGraftedForest paperGlobal)
      (u v : Fin parts.components.size),
      forestBottleneckValue actual.expansion.result.forest actual.expansion.result.height actual.expansion.result.terminalLeaf u v=
      forestBottleneckValue paper.expansion.result.forest paper.expansion.result.height paper.expansion.result.terminalLeaf u v := by
  let actualGlobal := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
  let paperGlobal := numericForestPaperGlobal prelude parts cuts hcuts
  change ∀(actual : StoredNumericGraftedForest actualGlobal) (paper : OuterGraftedForest paperGlobal) (u v : Fin parts.components.size),_
  intro actual paper u v
  let paperSource := (buildOuterGlobalEvents prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts)
    paperGlobal.terminals stars.values.threshold numericForestThreshold_correct cuts hcuts).val
  have hinj : Function.Injective paperGlobal.forest.index.leaf := buildClassedJoinForest_leaf_injective paperSource
  have hleaf : ∀t q,paperGlobal.forest.index.forest.parent q≠some (paperGlobal.forest.index.leaf t) :=
    buildClassedJoinForest_leaf_is_leaf paperSource
  by_cases same : actualGlobal.terminals.partition.part u=actualGlobal.terminals.partition.part v
  · have samePaper := (numericGlobalTerminal_same_iff actualGlobal.terminals paperGlobal.terminals u v).mp same
    rw [StoredNumericGraftedForest.inner_bottleneck_value actual actualGlobal.leaf_injective actualGlobal.leaf_is_leaf u v same,
      OuterGraftedForest.inner_bottleneck_value paper hinj hleaf u v samePaper]
    rw [actual.inner_eq,paper.inner_eq]
    exact numericPrunedInnerForest_query_eq (prelude:=prelude) parts paperGlobal.terminals u v
  · have differentPaper : paperGlobal.terminals.partition.part u≠paperGlobal.terminals.partition.part v :=
      fun h =>same ((numericGlobalTerminal_same_iff actualGlobal.terminals paperGlobal.terminals u v).mpr h)
    rw [StoredNumericGraftedForest.cross_bottleneck_value actual actualGlobal.leaf_injective actualGlobal.leaf_is_leaf u v same,
      OuterGraftedForest.cross_bottleneck_value paper hinj hleaf u v differentPaper]
    have h := buildStoredNumericGlobalClassForest_query_reference prelude parts cuts hcuts
      (Fin.castAdd G.n (actualGlobal.terminals.partition.part u)) (Fin.castAdd G.n (actualGlobal.terminals.partition.part v))
    rw [numericGlobalVertexEquiv_part,numericGlobalVertexEquiv_part] at h
    exact h
end SSSP.Outer
