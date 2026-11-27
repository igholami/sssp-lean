import SSSP.Outer.StoredNumericGlobalEventCost
import SSSP.Outer.StoredNumericInnerForestCost
import SSSP.Outer.StoredNumericNormalizedForest
import SSSP.Local.ClassOrderReconstructionCost

/-! Composition of the actual numeric global, inner and graft-normalization
traces. All sizes below belong to returned arrays and event streams. -/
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

theorem StoredNumericGlobalClassForest.records_length (global : StoredNumericGlobalClassForest prelude parts) :
    global.forest.records.length=global.events.length := by
  rw [global.forest.records_eq,List.length_map]
  exact global.forest.ordered_perm.length_eq

theorem buildStoredNumericGlobalClassForest_cost (cuts : List (Fin G.m))
    (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    let terminals :=buildStoredNumericGlobalTerminals prelude parts
    let events :=buildStoredNumericGlobalEvents prelude parts terminals.val cuts hcuts
    let count :=terminals.val.partition.size+G.n
    (buildStoredNumericGlobalClassForest prelude parts cuts hcuts).cost≤
      terminals.cost+events.cost+2*prelude.result.support.grid.len+119*events.val.length+
      3*count*ufB1 count+40*count+1+1100*treeQueryOverhead*(count+events.val.length+1) := by
  dsimp only
  let terminals :=buildStoredNumericGlobalTerminals prelude parts
  let events :=buildStoredNumericGlobalEvents prelude parts terminals.val cuts hcuts
  have hn : 1≤terminals.val.partition.size+G.n := by have :=G.n_pos;omega
  have hf :=buildClassedJoinForest_cost events.val hn
  unfold buildStoredNumericGlobalClassForest
  simp only [Comp.cost,List.length_append]
  change terminals.cost+events.cost+(buildClassedJoinForest events.val).cost≤
    terminals.cost+events.cost+2*prelude.result.support.grid.len+119*events.val.length+
      3*(terminals.val.partition.size+G.n)*ufB1 (terminals.val.partition.size+G.n)+
      40*(terminals.val.partition.size+G.n)+1+
      1100*treeQueryOverhead*(terminals.val.partition.size+G.n+events.val.length+1)
  omega

theorem buildStoredNumericNormalizedForest_cost_stages (global : StoredNumericGlobalClassForest prelude parts)
    (hn : 1≤parts.components.size) :
    (buildStoredNumericNormalizedForest global).cost≤
      (buildStoredNumericInnerStream prelude parts).cost+2*(outerSeparateSteps D+1)+
      286*(buildStoredNumericInnerStream prelude parts).val.events.length+
      3*parts.components.size*ufB1 parts.components.size+1027*parts.components.size+
      192*(global.terminals.partition.size+G.n+global.events.length)+17 := by
  have hi :=buildStoredNumericPrunedInnerForest_cost prelude parts hn
  have hg :=buildStoredNumericGraftedForest_cost global
  have hnrm :=buildStoredNumericNormalizedForest_cost global
  rw [StoredNumericGlobalClassForest.records_length] at hg
  omega
end SSSP.Outer
