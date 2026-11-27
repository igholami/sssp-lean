import SSSP.Routing.RetainedSampleSort

/-! Erased record-view certificates for the actual retained sorted order. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

private theorem cast_finRange (a b : ℕ) (equal : a=b) :
    (List.finRange a).map (Fin.cast equal)=List.finRange b :=by
  cases equal
  simp

namespace RetainedSampleSort
variable {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}

/-- Erased mathematical list; executable consumers call the 20-op readRecord. -/
def records (data : RetainedSampleSort rows before) : List (SampledEdgeRecord G) :=
  data.order.columns.current.cells.toList.map (fun row=>rows.record (Fin.cast data.count_eq row))

@[simp] theorem records_length (data : RetainedSampleSort rows before) : data.records.length=data.count :=by
  simp only [records,List.length_map,Array.length_toList,data.order.columns.current.size_eq]

theorem records_perm (data : RetainedSampleSort rows before) : data.records.Perm rows.records :=by
  have mapped:=data.order_perm.map (fun row=>rows.record (Fin.cast data.count_eq row))
  have target : (List.finRange data.count).map (fun row=>rows.record (Fin.cast data.count_eq row))=rows.records :=by
    change (List.finRange data.count).map (rows.record ∘ Fin.cast data.count_eq)=_
    rw [←List.map_map,cast_finRange]
    rfl
  exact mapped.trans (List.Perm.of_eq target)

theorem records_sorted (data : RetainedSampleSort rows before) :
    data.records.Pairwise (fun a b=>a.weight≤b.weight) :=by
  unfold records
  rw [List.pairwise_map]
  simpa only [readSampleSortWeight_val] using data.order_sorted

theorem readRecord_at (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (data.readRecord i).val=data.records[i.val]'(by rw [data.records_length];exact i.isLt) :=by
  rw [readRecord_val]
  simp only [records,List.getElem_map,Array.getElem_toList]

end RetainedSampleSort
end SSSP.Routing
