import SSSP.Routing.RetainedRoutingSortedEventRead
import SSSP.Routing.RetainedRoutingMergeRun

/-! One actual sample preprocessing prefix: owned records→actual comparison
sort→materialized bands→scalar UF/merge metadata. Every stage consumes the
returned arrays, registers and arena cursor of its predecessor. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingSampleMergePreparation {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (rows : RetainedSampleRecordColumns capacity G n live)
    (vertices : ℕ) (vertices_eq : vertices=G.t) (before : ScalarArena capacity) where
  sorted : RetainedSampleSort rows before
  bands : RoutingSortedBands sorted vertices
  merged : RoutingMergeRunResult (readRoutingSortedEvent sorted vertices vertices_eq bands) bands.bands.after
    (bands.bands.assignedSpan::bands.bands.anchorSpan::sorted.order.secondSpan::sorted.order.firstSpan::live)

noncomputable def buildRoutingSampleMergePreparation {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (rows : RetainedSampleRecordColumns capacity G n live)
    (vertices : ℕ) (vertices_eq : vertices=G.t) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+42+4*n+13*vertices≤capacity) :
    Comp (RoutingSampleMergePreparation rows vertices vertices_eq before) :=by
  let sorted:=Comp.invoke fun _=>buildRetainedSampleSort rows before bounded disjoint (by omega)
  let bands:=Comp.invoke fun _=>buildRoutingSortedBands sorted.val vertices
    (by have a:=sorted.val.order.cursor_eq;have countEq:=sorted.val.count_eq;omega)
  let merged:=Comp.invoke fun _=>buildRoutingMergeRun (readRoutingSortedEvent sorted.val vertices vertices_eq bands.val)
    bands.val.bands.after _ bands.val.bands.bounded bands.val.bands.current.assignedOwned.2
    (by have a:=sorted.val.order.cursor_eq;have b:=bands.val.bands.cursor_eq;have countEq:=sorted.val.count_eq;omega)
  exact ⟨{sorted:=sorted.val,bands:=bands.val,merged:=merged.val},sorted.trace++bands.trace++merged.trace⟩

end SSSP.Routing
