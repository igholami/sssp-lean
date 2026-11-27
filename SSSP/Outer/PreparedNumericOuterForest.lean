import SSSP.Outer.PreparedNumericOuterPartitionSource
import SSSP.Outer.StoredNumericNormalizedForest

/-! Retain the actually executed global and expanded inner forests beside the
same numeric part/atom source. All event producers address returned caches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericGlobalClassForest buildStoredNumericNormalizedForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (source : PreparedNumericOuterPartitionSource columns base)
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

structure PreparedNumericOuterForest where
  global : StoredNumericGlobalClassForest source.grid source.parts.partData
  global_eq : global=(buildStoredNumericGlobalClassForest source.grid source.parts.partData cuts hcuts).val
  forest : StoredNumericNormalizedForest global
  forest_eq : forest=(buildStoredNumericNormalizedForest global).val

noncomputable def buildPreparedNumericOuterForest : Comp (PreparedNumericOuterForest source cuts hcuts) :=
  let global := buildStoredNumericGlobalClassForest source.grid source.parts.partData cuts hcuts
  let forest := buildStoredNumericNormalizedForest global.val
  {val := ⟨global.val,rfl,forest.val,rfl⟩,trace := global.trace++forest.trace}

 theorem buildPreparedNumericOuterForest_cost :
    (buildPreparedNumericOuterForest source cuts hcuts).cost=
      (buildStoredNumericGlobalClassForest source.grid source.parts.partData cuts hcuts).cost+
      (buildStoredNumericNormalizedForest (buildStoredNumericGlobalClassForest source.grid source.parts.partData cuts hcuts).val).cost := by
  simp only [buildPreparedNumericOuterForest,Comp.cost,List.length_append]
end SSSP.Outer
