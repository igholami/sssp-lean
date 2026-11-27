import SSSP.Routing.RetainedSampleSort
import SSSP.Routing.RetainedRoutingBandRead
import SSSP.Routing.RetainedRoutingBandsRange
import SSSP.Routing.StoredSamplingParameters

/-! Actual sorted-weight reader and cached-vertex-count band preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def readRoutingSortedWeight {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (i : Fin data.count) : Comp ℝ :=
  let handle:=readRetainedScalar data.order.columns.current data.order.columns.currentOwned i
  let weight:=readRetainedScalar data.sourceColumns.weight data.sourceColumns.weightOwned (Fin.cast data.count_eq handle.val)
  ⟨weight.val,handle.trace++weight.trace⟩

 theorem readRoutingSortedWeight_cost {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (i : Fin data.count) : (readRoutingSortedWeight data i).cost=8 :=by
  unfold readRoutingSortedWeight
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar data.order.columns.current data.order.columns.currentOwned i).cost+
    (readRetainedScalar data.sourceColumns.weight data.sourceColumns.weightOwned _).cost=8
  rw [readRetainedScalar_cost,readRetainedScalar_cost]

 theorem readRoutingSortedWeight_val {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (readRoutingSortedWeight data i).val=(data.readRecord i).val.weight :=by
  simp only [readRoutingSortedWeight,RetainedSampleSort.readRecord,RetainedSampleRecordColumns.readRecord,readRetainedScalar_val]

structure RoutingSortedBands {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ) where
  exponent : ℕ
  exponent_eq : exponent=Nat.clog 2 (4*vertices)
  bands : RoutingBandsResult data.count data.order.after (data.order.secondSpan::data.order.firstSpan::live)
  classes_valid : ∀i : Fin data.count,(bands.readAssigned i).val<bands.current.used

noncomputable def buildRoutingSortedBands {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ)
    (space : data.order.after.cursor+6+2*data.count≤capacity) : Comp (RoutingSortedBands data vertices) :=by
  let exponent:=Comp.invoke fun _=>buildStoredTExponent vertices
  let bands:=Comp.invoke fun _=>buildRoutingBands data.count (readRoutingSortedWeight data) exponent.val.val
    data.order.after _ data.order.bounded data.order.columns.currentOwned.2 space
  let out : RoutingSortedBands data vertices := {
    exponent:=exponent.val.val
    exponent_eq:=exponent.val.property
    bands:=bands.val
    classes_valid:=by
      intro i
      exact buildRoutingBands_class_bound data.count (readRoutingSortedWeight data) exponent.val.val
        data.order.after _ data.order.bounded data.order.columns.currentOwned.2 space i }
  exact ⟨out,exponent.trace++bands.trace⟩


 theorem buildRoutingSortedBands_cost {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) (vertices : ℕ)
    (space : data.order.after.cursor+6+2*data.count≤capacity) :
    (buildRoutingSortedBands data vertices space).cost≤
      (5*Nat.clog 2 (4*vertices)+50)*data.count+8*Nat.clog 2 (4*vertices)+44 :=by
  have he:=buildStoredTExponent_cost vertices
  have hb:=buildRoutingBands_cost data.count (readRoutingSortedWeight data) (buildStoredTExponent vertices).val.val
    data.order.after _ data.order.bounded data.order.columns.currentOwned.2 space 8
    (fun i=>le_of_eq (readRoutingSortedWeight_cost data i))
  rw [buildStoredTExponent_val] at hb
  have coefficient : 8+5*Nat.clog 2 (4*vertices)+42=5*Nat.clog 2 (4*vertices)+50 :=by omega
  rw [coefficient] at hb
  unfold buildRoutingSortedBands
  simp only [Comp.invoke_val,buildStoredTExponent_val]
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at he hb
  omega

end SSSP.Routing
