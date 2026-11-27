import SSSP.Outer.StoredNumericInnerForest
import SSSP.Outer.StoredNumericPrunedInnerForest
import SSSP.Outer.StoredNumericInnerStreamCost

/-! Cost composition uses the actual bucket/copy/Kruskal/flatten/prune traces.
The raw inner builder does not build a query oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps buildStoredNumericInnerStream copyNumericInnerRounded storedBucketOrder
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

 theorem StoredNumericInnerForest.records_length (out : StoredNumericInnerForest prelude parts) :
    out.records.length=out.stream.events.length := by
  rw [out.records_eq,List.length_map]
  exact out.ordered_perm.length_eq

 theorem buildStoredNumericInnerForest_cost (hn : 1≤parts.components.size) :
    (buildStoredNumericInnerForest prelude parts).cost≤
      (buildStoredNumericInnerStream prelude parts).cost+2*(outerSeparateSteps D+1)+
      119*(buildStoredNumericInnerStream prelude parts).val.events.length+
      3*parts.components.size*ufB1 parts.components.size+40*parts.components.size+1 := by
  let stream := buildStoredNumericInnerStream prelude parts
  let ordered := storedBucketOrder StoredNumericInnerEvent.classID stream.val.events
  let records := copyNumericInnerRounded prelude parts ordered.val
  let raw := buildSortedRecordForestData records.val
  have hol : ordered.val.length=stream.val.events.length :=
    (storedBucketOrder_perm StoredNumericInnerEvent.classID stream.val.events).length_eq
  have hrl : records.val.length=stream.val.events.length := by rw [copyNumericInnerRounded_val,List.length_map,hol]
  have ho := storedBucketOrder_cost StoredNumericInnerEvent.classID stream.val.events
  have hr := copyNumericInnerRounded_cost prelude parts ordered.val
  have hf := buildSortedRecordForestData_cost records.val hn
  change ordered.cost=2*(outerSeparateSteps D+1)+6*stream.val.events.length at ho
  change records.cost=_ at hr
  change raw.cost≤_ at hf
  rw [hol] at hr
  rw [hrl] at hf
  unfold buildStoredNumericInnerForest
  simp only [Comp.cost,List.length_append]
  change stream.cost+ordered.cost+records.cost+raw.cost≤stream.cost+2*(outerSeparateSteps D+1)+
    119*stream.val.events.length+3*parts.components.size*ufB1 parts.components.size+40*parts.components.size+1
  omega

 theorem buildStoredNumericPrunedInnerForest_cost (hn : 1≤parts.components.size) :
    (buildStoredNumericPrunedInnerForest prelude parts).cost≤
      (buildStoredNumericInnerStream prelude parts).cost+2*(outerSeparateSteps D+1)+
      286*(buildStoredNumericInnerStream prelude parts).val.events.length+
      3*parts.components.size*ufB1 parts.components.size+211*parts.components.size+6 := by
  have hi := buildStoredNumericInnerForest_cost prelude parts hn
  have hp := pruneStoredNumericInnerForest_cost prelude parts (buildStoredNumericInnerForest prelude parts).val
  have hl := StoredNumericInnerForest.records_length prelude parts (buildStoredNumericInnerForest prelude parts).val
  change (buildStoredNumericInnerForest prelude parts).val.records.length=
    (buildStoredNumericInnerStream prelude parts).val.events.length at hl
  rw [hl] at hp
  rw [buildStoredNumericPrunedInnerForest,Comp.bind_cost']
  omega

end SSSP.Outer
