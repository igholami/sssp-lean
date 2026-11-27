import SSSP.Outer.StoredNumericActivationClasses
import SSSP.Outer.StoredNumericCorridorClasses
import SSSP.Outer.StoredNumericAlignedClasses
import SSSP.Outer.StoredNumericTerminalRelabeling
import SSSP.Local.ClassedJoinForestShape

/-! Global joins execute on actual returned numeric arrays: state activation,
physical corridors and aligned selected edges use one retained numeric grid.
Contraction and endpoint rewriting are computed before classed Kruskal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

 theorem relabelNumericGlobalEvents_originals (out : StoredNumericGlobalTerminals prelude parts)
    (mapping : Fin (prep.special.size+G.n)→Fin (out.partition.size+G.n))
    (events : List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n))) :
    (relabelNumericGlobalEvents out mapping events).val.map ClassifiedJoinRecord.original=
      events.map (fun e =>(mapping e.original.1,mapping e.original.2.1,e.original.2.2)) := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [relabelNumericGlobalEvents,Comp.bind_val',Comp.emit_val,List.map_cons,
      copyRelabeledClassifiedEvent_original,ih]

noncomputable def buildStoredNumericGlobalEvents (out : StoredNumericGlobalTerminals prelude parts)
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    Comp (List (ClassifiedJoinRecord prelude.result.support.grid (out.partition.size+G.n))) :=
  Comp.bind (buildStoredNumericActivationClasses prep stars base prelude (List.finRange prep.special.size)) fun activations =>
  Comp.bind (buildStoredNumericCorridorClasses prelude cuts hcuts) fun corridors =>
  Comp.bind (buildStoredNumericAlignedClasses prelude parts (List.finRange stars.blocks.size)) fun blocks =>
  Comp.bind (appendClassifiedEvents activations corridors) fun first =>
  Comp.bind (appendClassifiedEvents first blocks) fun events =>
  Comp.bind (buildNumericTerminalEndpointMap out) fun mapping =>
    relabelNumericGlobalEvents out mapping events

structure StoredNumericGlobalClassForest where
  terminals : StoredNumericGlobalTerminals prelude parts
  events : List (ClassifiedJoinRecord prelude.result.support.grid (terminals.partition.size+G.n))
  forest : ClassedJoinForest events
  forest_eq : forest=(buildClassedJoinForest events).val
  leaf_injective : Function.Injective forest.index.leaf
  leaf_is_leaf : ∀t q,forest.index.forest.parent q≠some (forest.index.leaf t)

noncomputable def buildStoredNumericGlobalClassForest (cuts : List (Fin G.m))
    (hcuts : ∀e∈cuts,e∈D.cutEdges) : Comp (StoredNumericGlobalClassForest prelude parts) := by
  let terminals := buildStoredNumericGlobalTerminals prelude parts
  let events := buildStoredNumericGlobalEvents prelude parts terminals.val cuts hcuts
  let forest := buildClassedJoinForest events.val
  exact {
    val := ⟨terminals.val,events.val,forest.val,rfl,buildClassedJoinForest_leaf_injective events.val,
      buildClassedJoinForest_leaf_is_leaf events.val⟩
    trace := terminals.trace++events.trace++forest.trace }

end SSSP.Outer
