import SSSP.Outer.StoredNumericInnerStreams
import SSSP.Primitives.StoredBucketOrder
import SSSP.Local.GroupedSortedRecordForest

/-! One raw Kruskal forest over actual part IDs. The stable bucket pass orders
integer keys; real merge heights are copied from the per-block algorithms. -/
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

def StoredNumericInnerEvent.rounded (event : StoredNumericInnerEvent prelude parts) :
    WeightedMergeRecord parts.components.size :=
  (event.original.2.sourcePart,event.original.2.targetPart,event.lower)

noncomputable def copyNumericInnerRounded : List (StoredNumericInnerEvent prelude parts) →
    Comp (List (WeightedMergeRecord parts.components.size))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead e.original.2.sourcePart) fun source =>
    Comp.bind (Comp.emit .arrayRead e.original.2.targetPart) fun target =>
    Comp.bind (Comp.emit .arrayRead e.lower) fun lower =>
    Comp.bind (Comp.emitN .arrayWrite 3 (source,target,lower)) fun record =>
    Comp.bind (copyNumericInnerRounded rest) fun tail =>Comp.emit .arrayWrite (record::tail)

@[simp] theorem copyNumericInnerRounded_val (events : List (StoredNumericInnerEvent prelude parts)) :
    (copyNumericInnerRounded prelude parts events).val=events.map (StoredNumericInnerEvent.rounded prelude parts) := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [copyNumericInnerRounded,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons,StoredNumericInnerEvent.rounded]

@[simp] theorem copyNumericInnerRounded_cost (events : List (StoredNumericInnerEvent prelude parts)) :
    (copyNumericInnerRounded prelude parts events).cost=7*events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [copyNumericInnerRounded,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val,Comp.emitN_val,ih,List.length_cons]
    omega

structure StoredNumericInnerForest where
  stream : StoredNumericInnerStream prelude parts
  ordered : List (StoredNumericInnerEvent prelude parts)
  ordered_perm : ordered.Perm stream.events
  class_order : ordered.Pairwise (fun a b =>a.classID≤b.classID)
  records : List (WeightedMergeRecord parts.components.size)
  records_eq : records=ordered.map (StoredNumericInnerEvent.rounded prelude parts)
  raw : SortedRecordForestData records

noncomputable def buildStoredNumericInnerForest : Comp (StoredNumericInnerForest prelude parts) := by
  let stream := buildStoredNumericInnerStream prelude parts
  let ordered := storedBucketOrder StoredNumericInnerEvent.classID stream.val.events
  let records := copyNumericInnerRounded prelude parts ordered.val
  let raw := buildSortedRecordForestData records.val
  exact {
    val := ⟨stream.val,ordered.val,storedBucketOrder_perm StoredNumericInnerEvent.classID stream.val.events,
      storedBucketOrder_sorted StoredNumericInnerEvent.classID stream.val.events,records.val,
      copyNumericInnerRounded_val prelude parts ordered.val,raw.val⟩
    trace := stream.trace++ordered.trace++records.trace++raw.trace }

end SSSP.Outer
