import SSSP.Local.RuntimeMiddleJoinStreamCost
import SSSP.Local.RuntimeMiddleJoinOrder
import SSSP.Local.RuntimeTinyJoinForest
import SSSP.Primitives.StoredBucketOrder

/-! One integer-key reconstruction pass for all middle blocks. Its state
terminals are the actual tiny representatives, read into a retained leaf table.
Equal-height suppression and terminal pruning remove unused allocation slots. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps
  buildRuntimeMiddleJoinStream storedBucketOrder buildSortedRecordForestData
  buildDependentTable flattenForestHeights TerminalForestPruning.buildTerminalPrunedForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
    (hlarge : 2*(L G.n)^4<G.n)

noncomputable def copyRuntimeMiddleRounded : List (RuntimeMiddleJoinEvent p prelude) →
    Comp (List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size))
  | [] =>Comp.pure []
  | event::rest =>
    Comp.bind (Comp.emit .arrayRead event.original.2.source) fun source =>
    Comp.bind (Comp.emit .arrayRead event.original.2.target) fun target =>
    Comp.bind (Comp.emit .arrayRead event.lower) fun lower =>
    Comp.bind (Comp.emitN .arrayWrite 3 (source,target,lower)) fun record =>
    Comp.bind (copyRuntimeMiddleRounded rest) fun tail =>Comp.emit .arrayWrite (record::tail)

@[simp] theorem copyRuntimeMiddleRounded_val (events : List (RuntimeMiddleJoinEvent p prelude)) :
    (copyRuntimeMiddleRounded p prelude events).val=events.map (RuntimeMiddleJoinEvent.rounded p prelude) := by
  induction events with
  | nil =>rfl
  | cons event rest ih =>simp only [copyRuntimeMiddleRounded,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
      ih,List.map_cons,RuntimeMiddleJoinEvent.rounded]

@[simp] theorem copyRuntimeMiddleRounded_cost (events : List (RuntimeMiddleJoinEvent p prelude)) :
    (copyRuntimeMiddleRounded p prelude events).cost=7*events.length := by
  induction events with
  | nil =>rfl
  | cons event rest ih =>
    simp only [copyRuntimeMiddleRounded,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,ih,List.length_cons]
    omega

noncomputable def copyRuntimeMiddleTerminal {k : ℕ}
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (leaf : Fin computed.prepared.packing.arrays.inverse.size→Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) : Comp (Fin k) :=
  Comp.bind (Comp.emit .arrayRead (representative.val v)) fun representativeId =>
    Comp.bind (Comp.emit .arrayRead (leaf representativeId)) fun terminal =>Comp.emit .arrayWrite terminal

@[simp] theorem copyRuntimeMiddleTerminal_val {k : ℕ}
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (leaf : Fin computed.prepared.packing.arrays.inverse.size→Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (copyRuntimeMiddleTerminal p prelude representative leaf v).val=leaf (representative.val v) := by
  simp only [copyRuntimeMiddleTerminal,Comp.bind_val',Comp.emit_val]

@[simp] theorem copyRuntimeMiddleTerminal_cost {k : ℕ}
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (leaf : Fin computed.prepared.packing.arrays.inverse.size→Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (copyRuntimeMiddleTerminal p prelude representative leaf v).cost=3 := by
  simp only [copyRuntimeMiddleTerminal,Comp.bind_cost',Comp.emit_val,Comp.emit_cost]

 theorem buildRuntimeMiddleTerminals_cost {k : ℕ}
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (leaf : Fin computed.prepared.packing.arrays.inverse.size→Fin k) :
    (buildDependentTable (copyRuntimeMiddleTerminal p prelude representative leaf)).cost=
      5*computed.prepared.packing.arrays.inverse.size := by
  rw [buildDependentTable_cost]
  simp only [copyRuntimeMiddleTerminal_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

structure RuntimeMiddleJoinForest (representative : RuntimeTinyRepresentativeArray p prelude) where
  source : RuntimeMiddleJoinStream p prelude hlarge
  ordered : List (RuntimeMiddleJoinEvent p prelude)
  ordered_perm : ordered.Perm source.events
  class_order : ordered.Pairwise (fun a b =>a.classID≤b.classID)
  records : List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
  records_eq : records=ordered.map (RuntimeMiddleJoinEvent.rounded p prelude)
  raw : SortedRecordForestData records
  terminal : Fin computed.prepared.packing.arrays.inverse.size→
    Fin (computed.prepared.packing.arrays.inverse.size+records.length)
  terminal_eq : ∀v,terminal v=enumeratedKruskalLeaf records (representative.val v)
  flattened : HeightFlattenedForest raw.forest terminal raw.merges.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest terminal raw.merges.height

noncomputable def buildRuntimeMiddleJoinForest (representative : RuntimeTinyRepresentativeArray p prelude) :
    Comp (RuntimeMiddleJoinForest p prelude hlarge representative) := by
  let source := buildRuntimeMiddleJoinStream p prelude hlarge
  let ordered := storedBucketOrder RuntimeMiddleJoinEvent.classID source.val.events
  let records := copyRuntimeMiddleRounded p prelude ordered.val
  let raw := buildSortedRecordForestData records.val
  let terminal := buildDependentTable (copyRuntimeMiddleTerminal p prelude representative (enumeratedKruskalLeaf records.val))
  let flat := flattenForestHeights raw.val.forest terminal.val raw.val.merges.height
  let pruned := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest terminal.val raw.val.merges.height
  exact {
    val:={
      source:=source.val
      ordered:=ordered.val
      ordered_perm:=storedBucketOrder_perm RuntimeMiddleJoinEvent.classID source.val.events
      class_order:=storedBucketOrder_sorted RuntimeMiddleJoinEvent.classID source.val.events
      records:=records.val
      records_eq:=copyRuntimeMiddleRounded_val p prelude ordered.val
      raw:=raw.val
      terminal:=terminal.val
      terminal_eq:=by intro v;rw [buildDependentTable_val,copyRuntimeMiddleTerminal_val]
      flattened:=flat.val
      result:=pruned.val }
    trace:=source.trace++ordered.trace++records.trace++raw.trace++terminal.trace++flat.trace++pruned.trace }

 theorem buildRuntimeMiddleJoinForest_cost (representative : RuntimeTinyRepresentativeArray p prelude) :
    (buildRuntimeMiddleJoinForest p prelude hlarge representative).cost≤8*computed.prepared.partition.size+
      (564+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*computed.prepared.packing.arrays.inverse.size+
      3*computed.prepared.packing.arrays.inverse.size*ufB1 computed.prepared.packing.arrays.inverse.size+
      2*runtimeSeparateSteps G T data+4 := by
  let source := buildRuntimeMiddleJoinStream p prelude hlarge
  let ordered := storedBucketOrder RuntimeMiddleJoinEvent.classID source.val.events
  let records := copyRuntimeMiddleRounded p prelude ordered.val
  let raw := buildSortedRecordForestData records.val
  let terminal := buildDependentTable (copyRuntimeMiddleTerminal p prelude representative (enumeratedKruskalLeaf records.val))
  let flat := flattenForestHeights raw.val.forest terminal.val raw.val.merges.height
  let pruned := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest terminal.val raw.val.merges.height
  have hn : 1≤computed.prepared.packing.arrays.inverse.size := by
    have h := (computed.prepared.packing.index ((localRadialParams G T data.decomp).inNativeState
      ⟨0,(reducedGraph G T).n_pos⟩)).isLt
    omega
  have hs := buildRuntimeMiddleJoinStream_cost p prelude hlarge
  have he := RuntimeMiddleJoinStream.events_length_le p prelude hlarge source.val
  have ho := storedBucketOrder_cost RuntimeMiddleJoinEvent.classID source.val.events
  have hc := copyRuntimeMiddleRounded_cost p prelude ordered.val
  have hr := buildSortedRecordForestData_cost records.val hn
  have ht := buildRuntimeMiddleTerminals_cost p prelude representative (enumeratedKruskalLeaf records.val)
  have hf := flattenForestHeights_cost raw.val.forest terminal.val raw.val.merges.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest terminal.val raw.val.merges.height
  have hol : ordered.val.length=source.val.events.length :=
    (storedBucketOrder_perm RuntimeMiddleJoinEvent.classID source.val.events).length_eq
  have hrl : records.val.length=source.val.events.length := by rw [copyRuntimeMiddleRounded_val,List.length_map,hol]
  change source.cost≤_ at hs
  change ordered.cost=_ at ho
  change records.cost=_ at hc
  change raw.cost≤_ at hr
  change terminal.cost=_ at ht
  change flat.cost≤_ at hf
  change pruned.cost≤_ at hp
  conv at hc => rhs;rw [hol]
  conv at hr => rhs;rw [hrl]
  conv at hf => rhs;rw [hrl]
  conv at hp => rhs;rw [hrl]
  unfold buildRuntimeMiddleJoinForest
  simp only [Comp.cost,List.length_append]
  change source.cost+ordered.cost+records.cost+raw.cost+terminal.cost+flat.cost+pruned.cost≤_
  nlinarith

end SSSP.Local
