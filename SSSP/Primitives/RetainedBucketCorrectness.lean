import SSSP.Primitives.HandleBucketCollection
import SSSP.Primitives.RetainedBucketAllocation
import SSSP.Primitives.SearchSelect

/-! Semantic connection to stable counting sort. Every list operation in this
module occurs only in theorem statements/proofs; output generation is the
retained pointer-column traversal proved in HandleBucketCollection. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace RetainedBucketAllocation
variable {capacity n k : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

@[simp] theorem initial_chain (a : RetainedBucketAllocation n k before live) (key : Fin k) :
    a.buckets.chain key=[] :=by
  unfold RetainedHandleBuckets.chain
  change a.buckets.chainFrom (a.heads.cells[key.val]'(by rw [a.heads.size_eq];exact key.isLt))=[]
  rw [a.heads_filled,RetainedHandleBuckets.chainFrom_sentinel]

theorem built_chain (a : RetainedBucketAllocation n k before live)
    (getKey : Fin n→Comp (Fin k)) (key : Fin k) :
    (RetainedHandleBuckets.build getKey n (le_refl _) a.buckets a.headsAbove).val.chain key=
      (List.finRange n).filter (fun i=>decide ((getKey i).val=key)) :=by
  rw [RetainedHandleBuckets.build_chain,initial_chain,List.append_nil,
    List.take_of_length_le (by rw [List.length_finRange])]

theorem built_remaining (a : RetainedBucketAllocation n k before live)
    (getKey : Fin n→Comp (Fin k)) :
    (RetainedHandleBuckets.build getKey n (le_refl _) a.buckets a.headsAbove).val.remaining 0=
      (countingSort k (fun i=>(getKey i).val) (List.finRange n)).val :=by
  rw [countingSort_reference_value]
  simp only [RetainedHandleBuckets.remaining,List.drop_zero]
  congr 1
  funext key
  exact built_chain a getKey key

theorem built_length (a : RetainedBucketAllocation n k before live)
    (getKey : Fin n→Comp (Fin k)) :
    ((RetainedHandleBuckets.build getKey n (le_refl _) a.buckets a.headsAbove).val.remaining 0).length=n :=by
  rw [built_remaining]
  simpa only [List.length_finRange] using
    (countingSort_perm k (fun i=>(getKey i).val) (List.finRange n)).length_eq
end RetainedBucketAllocation

/-- Stable counting-sort values commute with replacing handles by their
represented records. Used only as an erased correctness equation. -/
theorem countingSort_reference_map {α β : Type} (k : ℕ) (key : β→Fin k)
    (f : α→β) (xs : List α) :
    (countingSort k (fun x=>key (f x)) xs).val.map f=
      (countingSort k key (xs.map f)).val :=by
  rw [countingSort_reference_value,countingSort_reference_value,List.map_flatMap]
  congr 1
  funext j
  rw [List.filter_map]
  rfl

theorem retainedArray_indices_toList {capacity p n : ℕ}
    (input : RetainedScalarArray capacity (Fin p) n) :
    (List.finRange n).map (fun i=>input.cells[i.val]'(by rw [input.size_eq];exact i.isLt))=input.cells.toList :=by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_finRange,Array.length_toList,input.size_eq]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,Fin.val_cast,Array.getElem_toList]

/-- Fixed register-bundle view of an already produced zero register and output
handle. All remaining fields are erased range/ownership proofs. -/
@[inline] def initialBucketCollection {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
    (b : RetainedHandleBuckets capacity n k live)
    (input : RetainedScalarArray capacity (Fin p) n)
    (output : RetainedScalarArray capacity (Fin p) n) (output_owned : ScalarArrayOwnership live output)
    (source_separate : input.span.Disjoint output.span)
    (next_separate : b.next.span.Disjoint output.span)
    (heads_separate : b.heads.span.Disjoint output.span)
    (total : (b.remaining 0).length=n) (zero : ℕ) (sameZero : zero=0) :
    HandleBucketCollectionState b input where
  key:=zero
  key_le:=by rw [sameZero];omega
  transfer:={
    position:=n
    position_le:=le_refl _
    output:=output
    output_owned:=output_owned
    input_separate:=source_separate
    next_separate:=next_separate
    heads_separate:=heads_separate
    cursor:=zero
    room:=by rw [sameZero,RetainedHandleBuckets.chainFrom_sentinel];simp }
  room:=by simpa only [sameZero,Nat.zero_add] using total.le

/-- Traverse the buckets into an existing disjoint retained output. The only
new scalar initialization is the actual zero counter; both cursors initially
alias that returned register. -/
noncomputable def writeRetainedBuckets {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
    (b : RetainedHandleBuckets capacity n k live)
    (input : RetainedScalarArray capacity (Fin p) n) (input_owned : ScalarArrayOwnership live input)
    (output : RetainedScalarArray capacity (Fin p) n) (output_owned : ScalarArrayOwnership live output)
    (source_separate : input.span.Disjoint output.span)
    (next_separate : b.next.span.Disjoint output.span)
    (heads_separate : b.heads.span.Disjoint output.span)
    (total : (b.remaining 0).length=n) : Comp (RetainedScalarArray capacity (Fin p) n) :=by
  let zero:=Comp.wordAdd 0 0
  let state:=initialBucketCollection b input output output_owned source_separate next_separate
    heads_separate total zero.val (by rfl)
  let call:=Comp.emit .call ()
  let result:=HandleBucketCollectionState.collect b input input_owned state
  exact ⟨result.val.val.transfer.output,zero.trace++call.trace++result.trace⟩
section WriteProperties
variable {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
variable (b : RetainedHandleBuckets capacity n k live)
variable (input : RetainedScalarArray capacity (Fin p) n) (input_owned : ScalarArrayOwnership live input)
variable (output : RetainedScalarArray capacity (Fin p) n) (output_owned : ScalarArrayOwnership live output)
variable (source_separate : input.span.Disjoint output.span)
variable (next_separate : b.next.span.Disjoint output.span)
variable (heads_separate : b.heads.span.Disjoint output.span)
variable (total : (b.remaining 0).length=n)

theorem writeRetainedBuckets_cost :
    (writeRetainedBuckets b input input_owned output output_owned source_separate next_separate heads_separate total).cost=
      16*n+11*k+4 :=by
  unfold writeRetainedBuckets
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.wordAdd_cost,Comp.emit_cost,HandleBucketCollectionState.collect_cost,
    initialBucketCollection,Comp.wordAdd_val,Nat.zero_add,Nat.sub_zero,total]
  omega

theorem writeRetainedBuckets_span :
    (writeRetainedBuckets b input input_owned output output_owned source_separate next_separate heads_separate total).val.span=output.span :=by
  simp only [writeRetainedBuckets,HandleBucketCollectionState.collect_output_span,initialBucketCollection]

theorem writeRetainedBuckets_contents :
    (writeRetainedBuckets b input input_owned output output_owned source_separate next_separate heads_separate total).val.cells.toList=
      (b.remaining 0).map (fun node=>input.cells[node.val]'(by rw [input.size_eq];exact node.isLt)) :=by
  let start:=initialBucketCollection b input output output_owned source_separate next_separate heads_separate total 0 rfl
  let result:=HandleBucketCollectionState.collect b input input_owned start
  have cursor : result.val.val.transfer.cursor=n :=by
    have h:=HandleBucketCollectionState.collect_cursor b input input_owned start
    simpa only [result,start,initialBucketCollection,Nat.zero_add,total] using h
  have filledPrefix:=HandleBucketCollectionState.collect_prefix b input input_owned start
  change result.val.val.transfer.output.cells.toList.take result.val.val.transfer.cursor=
    output.cells.toList.take 0++(b.remaining 0).map (fun node=>input.cells[node.val]'_) at filledPrefix
  rw [cursor,List.take_zero,List.nil_append] at filledPrefix
  have size : result.val.val.transfer.output.cells.toList.length=n :=by
    rw [Array.length_toList,result.val.val.transfer.output.size_eq]
  rw [List.take_of_length_le size.le] at filledPrefix
  change result.val.val.transfer.output.cells.toList=_
  exact filledPrefix
end WriteProperties
end SSSP.Primitives
