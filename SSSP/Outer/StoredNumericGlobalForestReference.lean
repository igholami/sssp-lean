import SSSP.Outer.StoredNumericGlobalRecordReference

/-! Exact queries of the returned numeric global forest are those of the
paper reference, using only an erased correspondence of computed union IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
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

 theorem buildStoredNumericGlobalClassForest_query_reference :
    let actual := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
    let paper := numericForestPaperGlobal prelude parts cuts hcuts
    ∀u v : Fin (actual.terminals.partition.size+G.n),
      (actual.forest.index.query u v).val=
        (paper.forest.index.query
          (numericGlobalVertexEquiv actual.terminals paper.terminals u)
          (numericGlobalVertexEquiv actual.terminals paper.terminals v)).val := by
  let actual := (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).val
  let paper := numericForestPaperGlobal prelude parts cuts hcuts
  change ∀u v : Fin (actual.terminals.partition.size+G.n),_
  intro u v
  exact numericGlobalClassForest_query_eq actual.terminals paper.terminals cuts hcuts u v
end SSSP.Outer
