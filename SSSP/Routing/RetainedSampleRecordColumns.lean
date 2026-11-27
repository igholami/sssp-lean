import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.RetainedPivotInput

/-! Physical layout for sampled records. Each record is four scalar columns;
there is no record-sized RAM cell. The record and list views below are erased
specifications. Executed clients use readRecord and retain its four returned
registers, or read just the column that they need. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedSampleRecordColumns (capacity : ℕ) (G : PivotGraph) (n : ℕ)
    (live : List (ScalarSpan capacity)) where
  original : RetainedScalarArray capacity (Fin G.M) n
  source : RetainedScalarArray capacity (Fin G.t) n
  target : RetainedScalarArray capacity (Fin G.t) n
  weight : RetainedScalarArray capacity ℝ n
  originalOwned : ScalarArrayOwnership live original
  sourceOwned : ScalarArrayOwnership live source
  targetOwned : ScalarArrayOwnership live target
  weightOwned : ScalarArrayOwnership live weight

namespace RetainedSampleRecordColumns
variable {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}

/-- Specification-only decoding of initialized columns. -/
def record (rows : RetainedSampleRecordColumns capacity G n live) (i : Fin n) : SampledEdgeRecord G :=
  ⟨rows.original.cells[i.val]'(by rw [rows.original.size_eq];exact i.isLt),
   rows.source.cells[i.val]'(by rw [rows.source.size_eq];exact i.isLt),
   rows.target.cells[i.val]'(by rw [rows.target.size_eq];exact i.isLt),
   rows.weight.cells[i.val]'(by rw [rows.weight.size_eq];exact i.isLt)⟩

/-- Erased list view for existing probability and graph statements. -/
def records (rows : RetainedSampleRecordColumns capacity G n live) : List (SampledEdgeRecord G) :=
  (List.finRange n).map rows.record

@[simp] theorem records_length (rows : RetainedSampleRecordColumns capacity G n live) :
    rows.records.length=n :=by simp [records]

/-- Four returned scalar registers; construction of the inline bundle allocates
no record object and silently reads no additional fields. -/
def readRecord (rows : RetainedSampleRecordColumns capacity G n live) (i : Fin n) :
    Comp (SampledEdgeRecord G) :=
  let original:=readRetainedScalar rows.original rows.originalOwned i
  let source:=readRetainedScalar rows.source rows.sourceOwned i
  let target:=readRetainedScalar rows.target rows.targetOwned i
  let weight:=readRetainedScalar rows.weight rows.weightOwned i
  ⟨⟨original.val,source.val,target.val,weight.val⟩,
    original.trace++source.trace++target.trace++weight.trace⟩

@[simp] theorem readRecord_val (rows : RetainedSampleRecordColumns capacity G n live) (i : Fin n) :
    (rows.readRecord i).val=rows.record i :=by
  simp only [readRecord,record,readRetainedScalar_val]

@[simp] theorem readRecord_cost (rows : RetainedSampleRecordColumns capacity G n live) (i : Fin n) :
    (rows.readRecord i).cost=16 :=by
  unfold readRecord
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar rows.original rows.originalOwned i).cost+
    (readRetainedScalar rows.source rows.sourceOwned i).cost+
    (readRetainedScalar rows.target rows.targetOwned i).cost+
    (readRetainedScalar rows.weight rows.weightOwned i).cost=16
  rw [readRetainedScalar_cost,readRetainedScalar_cost,readRetainedScalar_cost,readRetainedScalar_cost]

/-- Extending the ambient inventory preserves all four existing columns. -/
def extend (rows : RetainedSampleRecordColumns capacity G n live)
    {α : Type} {k : ℕ} {before : ScalarArena capacity}
    (allocation : RetainedScalarAllocation α k before live) :
    RetainedSampleRecordColumns capacity G n (allocation.table.span::live) where
  original:=rows.original
  source:=rows.source
  target:=rows.target
  weight:=rows.weight
  originalOwned:=allocation.preserveOwnership rows.original rows.originalOwned
  sourceOwned:=allocation.preserveOwnership rows.source rows.sourceOwned
  targetOwned:=allocation.preserveOwnership rows.target rows.targetOwned
  weightOwned:=allocation.preserveOwnership rows.weight rows.weightOwned

end RetainedSampleRecordColumns
end SSSP.Routing
