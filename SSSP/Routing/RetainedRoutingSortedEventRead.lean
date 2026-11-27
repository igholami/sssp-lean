import SSSP.Routing.RetainedRoutingSortedBands
import SSSP.Routing.RetainedRoutingMergePass

/-! Actual merge-event reader: sorted handle, endpoint columns, real weight
column and assigned-band column. Vertex count is the retained input register. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingSortedBand_preserveOwnership {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    {data : RetainedSampleSort rows before} {vertices : ℕ} (bands : RoutingSortedBands data vertices)
    {α : Type} {k : ℕ} (table : RetainedScalarArray capacity α k)
    (owned : ScalarArrayOwnership (data.order.secondSpan::data.order.firstSpan::live) table) :
    ScalarArrayOwnership (bands.bands.assignedSpan::bands.bands.anchorSpan::data.order.secondSpan::data.order.firstSpan::live) table :=
  ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ owned.1),bands.bands.current.assignedOwned.2⟩

 def readRoutingSortedEvent {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ) (vertices_eq : vertices=G.t)
    (bands : RoutingSortedBands data vertices) (i : Fin data.count) : Comp (RoutingMergeEvent vertices) :=
  let handle:=readRetainedScalar data.order.columns.current
    (routingSortedBand_preserveOwnership bands _ data.order.columns.currentOwned) i
  let source:=readRetainedScalar data.sourceColumns.source
    (routingSortedBand_preserveOwnership bands _ data.sourceColumns.sourceOwned) (Fin.cast data.count_eq handle.val)
  let target:=readRetainedScalar data.sourceColumns.target
    (routingSortedBand_preserveOwnership bands _ data.sourceColumns.targetOwned) (Fin.cast data.count_eq handle.val)
  let weight:=readRetainedScalar data.sourceColumns.weight
    (routingSortedBand_preserveOwnership bands _ data.sourceColumns.weightOwned) (Fin.cast data.count_eq handle.val)
  let band:=bands.bands.readAssigned i
  ⟨⟨Fin.cast vertices_eq.symm source.val,Fin.cast vertices_eq.symm target.val,weight.val,band.val⟩,
    handle.trace++source.trace++target.trace++weight.trace++band.trace⟩

 theorem readRoutingSortedEvent_cost {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ) (vertices_eq : vertices=G.t)
    (bands : RoutingSortedBands data vertices) (i : Fin data.count) :
    (readRoutingSortedEvent data vertices vertices_eq bands i).cost=20 :=by
  unfold readRoutingSortedEvent RoutingBandsResult.readAssigned
  simp only [Comp.cost,List.length_append]
  simp only [readRetainedScalar,Comp.emit,List.length_append,List.length_cons,List.length_nil]

 theorem readRoutingSortedEvent_weight {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ) (vertices_eq : vertices=G.t)
    (bands : RoutingSortedBands data vertices) (i : Fin data.count) :
    (readRoutingSortedEvent data vertices vertices_eq bands i).val.weight=(data.readRecord i).val.weight :=by
  simp only [readRoutingSortedEvent,RetainedSampleSort.readRecord,RetainedSampleRecordColumns.readRecord,readRetainedScalar_val]

 theorem readRoutingSortedEvent_band {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ) (vertices_eq : vertices=G.t)
    (bands : RoutingSortedBands data vertices) (i : Fin data.count) :
    (readRoutingSortedEvent data vertices vertices_eq bands i).val.band=(bands.bands.readAssigned i).val :=rfl

end SSSP.Routing
