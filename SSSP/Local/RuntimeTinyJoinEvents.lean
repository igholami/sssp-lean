import SSSP.Local.StoredLocalTypeIOrders
import SSSP.Primitives.KruskalEventEnumeration

/-! Tiny-component join records come from the actual per-component comparison
sorts. Their endpoints are read through the computed block embeddings. One
concatenated stream is produced without sorting unrelated components together. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

noncomputable def runtimeTinyJoinRecord
    (B : Fin computed.prepared.partition.size) (e : Fin (computed.trees B).block.graph.m) :
    WeightedMergeRecord computed.prepared.packing.arrays.inverse.size :=
  ((computed.trees B).block.embed ((computed.trees B).block.graph.u e),
    (computed.trees B).block.embed ((computed.trees B).block.graph.v e),
    (computed.trees B).block.graph.w e)

noncomputable def copyRuntimeTinyJoinRecords (B : Fin computed.prepared.partition.size) :
    List (Fin (computed.trees B).block.graph.m) →
      Comp (List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size))
  | [] => Comp.pure []
  | e::rest =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.graph.u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.graph.v e)) fun v =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.graph.w e)) fun weight =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.embed u)) fun source =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.embed v)) fun target =>
      Comp.bind (Comp.emitN .arrayWrite 3 (source,target,weight)) fun record =>
      Comp.bind (copyRuntimeTinyJoinRecords B rest) fun tail => Comp.emit .arrayWrite (record::tail)

@[simp] theorem copyRuntimeTinyJoinRecords_val (B : Fin computed.prepared.partition.size)
    (edges : List (Fin (computed.trees B).block.graph.m)) :
    (copyRuntimeTinyJoinRecords B edges).val=edges.map (runtimeTinyJoinRecord B) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [copyRuntimeTinyJoinRecords,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons]
      rfl

@[simp] theorem copyRuntimeTinyJoinRecords_cost (B : Fin computed.prepared.partition.size)
    (edges : List (Fin (computed.trees B).block.graph.m)) :
    (copyRuntimeTinyJoinRecords B edges).cost=9*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [copyRuntimeTinyJoinRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        Comp.emitN_cost,ih,List.length_cons]
      omega

noncomputable def appendTinyJoinRecords {n : ℕ} :
    List (WeightedMergeRecord n) → List (WeightedMergeRecord n) → Comp (List (WeightedMergeRecord n))
  | [],tail => Comp.pure tail
  | record::rest,tail => Comp.bind (Comp.emit .arrayRead record) fun head =>
      Comp.bind (appendTinyJoinRecords rest tail) fun suffix => Comp.emit .arrayWrite (head::suffix)

@[simp] theorem appendTinyJoinRecords_val {n : ℕ} (front tail : List (WeightedMergeRecord n)) :
    (appendTinyJoinRecords front tail).val=front++tail := by
  induction front with
  | nil => rfl
  | cons e rest ih => simp only [appendTinyJoinRecords,Comp.bind_val',Comp.emit_val,ih,List.cons_append]

@[simp] theorem appendTinyJoinRecords_cost {n : ℕ} (front tail : List (WeightedMergeRecord n)) :
    (appendTinyJoinRecords front tail).cost=2*front.length := by
  induction front with
  | nil => rfl
  | cons e rest ih =>
      simp only [appendTinyJoinRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
      omega

noncomputable def readRuntimeTinyBlockEvents (B : Fin computed.prepared.partition.size)
    (orders : Fin (computed.trees B).block.graph.n→List (Fin (computed.trees B).block.graph.m)) :
    List (Fin (computed.trees B).block.graph.n) →
      Comp (List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size))
  | [] => Comp.pure []
  | key::rest => Comp.bind (Comp.emit .arrayRead (orders key)) fun edges =>
      Comp.bind (copyRuntimeTinyJoinRecords B edges) fun current =>
      Comp.bind (readRuntimeTinyBlockEvents B orders rest) fun tail => appendTinyJoinRecords current tail

@[simp] theorem readRuntimeTinyBlockEvents_val (B : Fin computed.prepared.partition.size)
    (orders : Fin (computed.trees B).block.graph.n→List (Fin (computed.trees B).block.graph.m))
    (keys : List (Fin (computed.trees B).block.graph.n)) :
    (readRuntimeTinyBlockEvents B orders keys).val=
      keys.flatMap (fun key =>(orders key).map (runtimeTinyJoinRecord B)) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
      simp only [readRuntimeTinyBlockEvents,Comp.bind_val',Comp.emit_val,copyRuntimeTinyJoinRecords_val,
        appendTinyJoinRecords_val,ih,List.flatMap_cons]

 theorem readRuntimeTinyBlockEvents_cost (B : Fin computed.prepared.partition.size)
    (orders : Fin (computed.trees B).block.graph.n→List (Fin (computed.trees B).block.graph.m))
    (keys : List (Fin (computed.trees B).block.graph.n)) :
    (readRuntimeTinyBlockEvents B orders keys).cost=
      keys.length+11*(keys.map (fun key =>(orders key).length)).sum := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
      simp only [readRuntimeTinyBlockEvents,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        copyRuntimeTinyJoinRecords_cost,appendTinyJoinRecords_cost,copyRuntimeTinyJoinRecords_val,
        List.length_map,ih,List.map_cons,List.sum_cons,List.length_cons]
      omega

noncomputable def readRuntimeTinyJoinEvents (p : RuntimeNamedSupportPrelude G T data computed)
    (orders : StoredLocalTypeIOrderTable p) : List (Fin computed.prepared.partition.size) →
      Comp (List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size))
  | [] => Comp.pure []
  | B::rest => Comp.bind (Comp.emit .arrayRead B) fun blockId =>
      Comp.bind (readRuntimeTinyBlockEvents blockId (orders blockId) (List.finRange _)) fun current =>
      Comp.bind (readRuntimeTinyJoinEvents p orders rest) fun tail => appendTinyJoinRecords current tail

@[simp] theorem readRuntimeTinyJoinEvents_val (p : RuntimeNamedSupportPrelude G T data computed)
    (orders : StoredLocalTypeIOrderTable p) (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeTinyJoinEvents p orders blocks).val=
      blocks.flatMap (fun B => (List.finRange (computed.trees B).block.graph.n).flatMap
        (fun key =>(orders B key).map (runtimeTinyJoinRecord B))) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      simp only [readRuntimeTinyJoinEvents,Comp.bind_val',Comp.emit_val,readRuntimeTinyBlockEvents_val,
        appendTinyJoinRecords_val,ih,List.flatMap_cons]

 theorem readRuntimeTinyJoinEvents_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (orders : StoredLocalTypeIOrderTable p) (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeTinyJoinEvents p orders blocks).cost=
      blocks.length+(blocks.map (fun B => (computed.trees B).block.graph.n+
        13*((List.finRange (computed.trees B).block.graph.n).map (fun key =>(orders B key).length)).sum)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      simp only [readRuntimeTinyJoinEvents,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        readRuntimeTinyBlockEvents_cost,List.length_finRange,appendTinyJoinRecords_cost,
        readRuntimeTinyBlockEvents_val,List.length_flatMap,List.length_map,
        ih,List.map_cons,List.sum_cons,List.length_cons]
      omega

structure RuntimeTinyJoinEvents (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) where
  orders : StoredLocalTypeIOrderTable p
  orders_eq : orders=(buildStoredLocalTypeIOrders p prelude).val
  records : List (WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
  records_eq : records=(readRuntimeTinyJoinEvents p orders (List.finRange _)).val

noncomputable def buildRuntimeTinyJoinEvents (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) : Comp (RuntimeTinyJoinEvents p prelude) :=
  (buildStoredLocalTypeIOrders p prelude).bindWith fun orders horders =>
    let records := readRuntimeTinyJoinEvents p orders (List.finRange _)
    ⟨⟨orders,horders,records.val,rfl⟩,records.trace⟩

end SSSP.Local
