import SSSP.Routing.RetainedRealSortAllocationCost
import SSSP.Routing.RetainedRealSortAllocationProperties
import SSSP.Routing.RetainedSampleRecordColumns

/-! Sort actual sampled-record columns by their retained real weights. The
loaded source length is copied and its returned word controls allocation and
all sort bounds. Record lists below are erased views only. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

@[inline] def readSampleSortWeight {capacity n count : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (countEq : count=n) (i : Fin count) : Comp ℝ :=
  readRetainedScalar rows.weight rows.weightOwned (Fin.cast countEq i)

@[simp] theorem readSampleSortWeight_val {capacity n count : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (countEq : count=n) (i : Fin count) :
    (readSampleSortWeight rows countEq i).val=(rows.record (Fin.cast countEq i)).weight :=by
  simp only [readSampleSortWeight,readRetainedScalar_val,RetainedSampleRecordColumns.record]

@[simp] theorem readSampleSortWeight_cost {capacity n count : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (countEq : count=n) (i : Fin count) :
    (readSampleSortWeight rows countEq i).cost=4 :=readRetainedScalar_cost _ _ _

structure RetainedSampleSort {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (before : ScalarArena capacity) where
  count : ℕ
  count_eq : count=n
  order : RetainedRealSortAllocation count before live
  order_sorted : order.columns.current.cells.toList.Pairwise
    (fun a b=>(readSampleSortWeight rows count_eq a).val≤(readSampleSortWeight rows count_eq b).val)
  order_perm : order.columns.current.cells.toList.Perm (List.finRange count)

noncomputable def buildRetainedSampleSort {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) : Comp (RetainedSampleSort rows before) :=by
  let count:=Comp.emit .wordAdd (rows.original.span.length+0)
  have countEq : count.val=n :=by simpa only [count,Comp.emit_val,Nat.add_zero] using rows.original.span_length_eq
  let order:=buildRetainedRealSort count.val (readSampleSortWeight rows countEq) before live bounded disjoint
    (by simpa only [countEq] using space)
  exact ⟨{
    count:=count.val
    count_eq:=countEq
    order:=order.val
    order_sorted:=buildRetainedRealSort_sorted _ _ _ _ _ _ _
    order_perm:=buildRetainedRealSort_perm _ _ _ _ _ _ _ },count.trace++order.trace⟩

theorem buildRetainedSampleSort_cost {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    (rows : RetainedSampleRecordColumns capacity G n live) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+6+2*n≤capacity) :
    (buildRetainedSampleSort rows before bounded disjoint space).cost≤91*(n+1)*(Nat.clog 2 (n+1)+1) :=by
  have countEq : rows.original.span.length+0=n :=by simpa using rows.original.span_length_eq
  have actual:=buildRetainedRealSort_cost (rows.original.span.length+0) (readSampleSortWeight rows countEq)
    before live bounded disjoint (by simpa only [countEq] using space) 4 (fun i=>le_of_eq (readSampleSortWeight_cost rows countEq i))
  unfold buildRetainedSampleSort
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  simp only [Comp.cost] at actual
  have normalized : 90*((rows.original.span.length+0)+1)*(Nat.clog 2 ((rows.original.span.length+0)+1)+1)=
      90*(n+1)*(Nat.clog 2 (n+1)+1) :=by rw [countEq]
  change _≤90*((rows.original.span.length+0)+1)*(Nat.clog 2 ((rows.original.span.length+0)+1)+1) at actual
  rw [normalized] at actual
  have room : 1≤(n+1)*(Nat.clog 2 (n+1)+1) :=by
    have positive : 0<(n+1)*(Nat.clog 2 (n+1)+1) :=by positivity
    omega
  have identity : 91*(n+1)*(Nat.clog 2 (n+1)+1)=
      90*(n+1)*(Nat.clog 2 (n+1)+1)+(n+1)*(Nat.clog 2 (n+1)+1) :=by ring
  rw [identity]
  omega

namespace RetainedSampleSort
variable {capacity n : ℕ} {G : PivotGraph} {live : List (ScalarSpan capacity)}
    {rows : RetainedSampleRecordColumns capacity G n live} {before : ScalarArena capacity}

def sourceColumns (data : RetainedSampleSort rows before) :
    RetainedSampleRecordColumns capacity G n (data.order.secondSpan::data.order.firstSpan::live) where
  original:=rows.original
  source:=rows.source
  target:=rows.target
  weight:=rows.weight
  originalOwned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rows.originalOwned.1),data.order.columns.currentOwned.2⟩
  sourceOwned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rows.sourceOwned.1),data.order.columns.currentOwned.2⟩
  targetOwned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rows.targetOwned.1),data.order.columns.currentOwned.2⟩
  weightOwned:=⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rows.weightOwned.1),data.order.columns.currentOwned.2⟩

@[inline] def readRecord (data : RetainedSampleSort rows before) (i : Fin data.count) : Comp (SampledEdgeRecord G) :=
  let position:=readRetainedScalar data.order.columns.current data.order.columns.currentOwned i
  let record:=data.sourceColumns.readRecord (Fin.cast data.count_eq position.val)
  ⟨record.val,position.trace++record.trace⟩

@[simp] theorem readRecord_val (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (data.readRecord i).val=rows.record (Fin.cast data.count_eq
      (data.order.columns.current.cells[i.val]'(by rw [data.order.columns.current.size_eq];exact i.isLt))) :=by
  simp only [readRecord,readRetainedScalar_val,RetainedSampleRecordColumns.readRecord_val,sourceColumns,
    RetainedSampleRecordColumns.record]

@[simp] theorem readRecord_cost (data : RetainedSampleSort rows before) (i : Fin data.count) :
    (data.readRecord i).cost=20 :=by
  unfold readRecord
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar data.order.columns.current data.order.columns.currentOwned i).cost+
    (data.sourceColumns.readRecord _).cost=20
  rw [readRetainedScalar_cost,RetainedSampleRecordColumns.readRecord_cost]

end RetainedSampleSort
end SSSP.Routing
