import SSSP.Routing.RetainedRoutingBandPaperReference
import SSSP.Routing.RetainedRoutingBandPassRefinement
import SSSP.Routing.RetainedSampleSortProperties

/-! Erased input record slices for the indexed band-reference proof. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingBandRecordRows {G : PivotGraph} {n : ℕ}
    (readRecord : Fin n→Comp (SampledEdgeRecord G)) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    List (SampledEdgeRecord G) :=
  match fuel with
  | 0=>[]
  | k+1=>(readRecord ⟨cursor,by omega⟩).val::routingBandRecordRows readRecord k (cursor+1) (by omega)

 theorem routingBandRecordRows_length {G : PivotGraph} {n : ℕ}
    (readRecord : Fin n→Comp (SampledEdgeRecord G)) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    (routingBandRecordRows readRecord fuel cursor bounds).length=fuel :=by
  induction fuel generalizing cursor with
  | zero=>rfl
  | succ fuel ih=>rw [routingBandRecordRows,List.length_cons,ih]

 theorem routingBandRecordRows_get {G : PivotGraph} {n : ℕ}
    (readRecord : Fin n→Comp (SampledEdgeRecord G)) (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (i : Fin fuel) :
    (routingBandRecordRows readRecord fuel cursor bounds)[i.val]'(by rw [routingBandRecordRows_length];exact i.isLt)=
      (readRecord ⟨cursor+i.val,by have:=i.isLt;omega⟩).val :=by
  induction fuel generalizing cursor with
  | zero=>exact Fin.elim0 i
  | succ fuel ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [routingBandRecordRows,Fin.val_zero,List.getElem_cons_zero,Nat.add_zero]
    · simp only [routingBandRecordRows,Fin.val_succ,List.getElem_cons_succ]
      rw [ih]
      congr 2
      apply Fin.ext
      change cursor+1+j.val=cursor+(j.val+1)
      omega

 theorem routingBandReferencePass_records {G : PivotGraph} {n : ℕ}
    (readWeight : Fin n→Comp ℝ) (readRecord : Fin n→Comp (SampledEdgeRecord G))
    (weights : ∀i,(readWeight i).val=(readRecord i).val.weight) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n) (reference : RoutingBandReference) :
    routingBandReferencePass readWeight exponent fuel cursor bounds reference=
      routingBandReferenceRecords exponent (routingBandRecordRows readRecord fuel cursor bounds) reference :=by
  induction fuel generalizing cursor reference with
  | zero=>rfl
  | succ fuel ih=>
    rw [routingBandReferencePass,routingBandRecordRows,routingBandReferenceRecords,weights]
    exact ih (cursor+1) _ _

 theorem routingBandRecordRows_sorted {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}
    (data : RetainedSampleSort rows before) :
    routingBandRecordRows data.readRecord data.count 0 (by omega)=data.records :=by
  apply List.ext_getElem
  · rw [routingBandRecordRows_length,data.records_length]
  · intro i hi hj
    have bound : i<data.count :=by simpa only [data.records_length] using hj
    have atIndex:=routingBandRecordRows_get data.readRecord data.count 0 (by omega) ⟨i,bound⟩
    simpa only [Nat.zero_add,data.readRecord_at] using atIndex

end SSSP.Routing
