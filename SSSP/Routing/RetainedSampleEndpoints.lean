import SSSP.Routing.RetainedSampleSortProperties

/-! Endpoints are read directly from actual sorted handles and scalar columns.
The original edge ID and real weight are not loaded by a connectivity pass. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RetainedSampleSort
variable {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}

 def readEndpoints (data : RetainedSampleSort rows before) (i : Fin data.count) : Comp (Fin G.t×Fin G.t) :=
  let handle:=readRetainedScalar data.order.columns.current data.order.columns.currentOwned i
  let u:=readRetainedScalar data.sourceColumns.source data.sourceColumns.sourceOwned (Fin.cast data.count_eq handle.val)
  let v:=readRetainedScalar data.sourceColumns.target data.sourceColumns.targetOwned (Fin.cast data.count_eq handle.val)
  ⟨(u.val,v.val),handle.trace++u.trace++v.trace⟩

 theorem readEndpoints_cost (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (data.readEndpoints i).cost=12 :=by
  unfold readEndpoints
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar data.order.columns.current data.order.columns.currentOwned i).cost+
    (readRetainedScalar data.sourceColumns.source data.sourceColumns.sourceOwned _).cost+
    (readRetainedScalar data.sourceColumns.target data.sourceColumns.targetOwned _).cost=12
  rw [readRetainedScalar_cost,readRetainedScalar_cost,readRetainedScalar_cost]

 theorem readEndpoints_val (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (data.readEndpoints i).val=((data.readRecord i).val.source,(data.readRecord i).val.target) :=by
  simp only [readEndpoints,readRecord,RetainedSampleRecordColumns.readRecord,readRetainedScalar_val]

end RetainedSampleSort
end SSSP.Routing
