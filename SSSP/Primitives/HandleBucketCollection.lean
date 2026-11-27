import SSSP.Primitives.HandleBucketDrain

/-! Ascending bucket traversal into a retained output column. Flattening is a
proof-only denotation; the runtime invokes the charged pointer-chain drain. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace RetainedHandleBuckets
variable {capacity n k : ℕ} {live : List (ScalarSpan capacity)}
def remaining (b : RetainedHandleBuckets capacity n k live) (cursor : ℕ) : List (Fin n) :=
  ((List.finRange k).drop cursor).flatMap b.chain

@[simp] theorem remaining_end (b : RetainedHandleBuckets capacity n k live) : b.remaining k=[] :=by
  have empty : (List.finRange k).drop k=[] :=List.drop_of_length_le (by rw [List.length_finRange])
  simp only [remaining,empty,List.flatMap_nil]

theorem remaining_step (b : RetainedHandleBuckets capacity n k live) (key : Fin k) :
    b.remaining key.val=b.chain key++b.remaining (key.val+1) :=by
  unfold remaining
  rw [List.drop_eq_getElem_cons (show key.val<(List.finRange k).length by simpa only [List.length_finRange] using key.isLt),List.flatMap_cons]
  have entry : (List.finRange k)[key.val]'(by simpa only [List.length_finRange] using key.isLt)=key :=by simp
  rw [entry]
end RetainedHandleBuckets

structure HandleBucketCollectionState {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
    (b : RetainedHandleBuckets capacity n k live)
    (input : RetainedScalarArray capacity (Fin p) n) where
  key : ℕ
  key_le : key≤k
  transfer : HandleBucketDrainState b input
  room : transfer.cursor+(b.remaining key).length≤n

namespace HandleBucketCollectionState
variable {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
variable (b : RetainedHandleBuckets capacity n k live)
variable (input : RetainedScalarArray capacity (Fin p) n)
variable (input_owned : ScalarArrayOwnership live input)

/-- Inline one bucket transfer, including the retained head lookup and actual
call of its pointer-chain draining routine. -/
@[inline] noncomputable def step (state : HandleBucketCollectionState b input)
    (active : state.key<k) : Comp (HandleBucketCollectionState b input) :=
  let key : Fin k:=⟨state.key,active⟩
  (readRetainedScalar b.heads b.heads_owned key).bindCertified fun head sameHead=>
  let prepared : HandleBucketDrainState b input := {
    state.transfer with
    position:=head
    position_le:=by rw [sameHead,readRetainedScalar_val];exact b.head_le key
    room:=by
      rw [sameHead,readRetainedScalar_val]
      have room:=state.room
      rw [show state.key=key.val from rfl,RetainedHandleBuckets.remaining_step] at room
      simp only [List.length_append] at room
      change state.transfer.cursor+(b.chain key).length≤n
      omega }
  Comp.bind (Comp.emit .call ()) fun _=>
  (HandleBucketDrainState.drain b input input_owned prepared).bindCertified fun finished sameFinished=>
  (Comp.wordAdd state.key 1).bindCertified fun nextKey sameKey=>
  Comp.pure {
    key:=nextKey
    key_le:=by rw [sameKey,Comp.wordAdd_val];omega
    transfer:=finished.val
    room:=by
      rw [sameKey,Comp.wordAdd_val,sameFinished,HandleBucketDrainState.drain_cursor]
      have room:=state.room
      rw [show state.key=key.val from rfl,RetainedHandleBuckets.remaining_step] at room
      simp only [List.length_append] at room
      dsimp only [prepared]
      rw [sameHead,readRetainedScalar_val]
      change state.transfer.cursor+(b.chain key).length+(b.remaining (state.key+1)).length≤n
      dsimp only [key] at room ⊢
      omega }

@[simp] theorem step_key (state : HandleBucketCollectionState b input) (active : state.key<k) :
    (step b input input_owned state active).val.key=state.key+1 :=by
  simp only [step,Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,Comp.wordAdd_val]

@[simp] theorem step_cost (state : HandleBucketCollectionState b input) (active : state.key<k) :
    (step b input input_owned state active).cost=16*(b.chain ⟨state.key,active⟩).length+8 :=by
  simp only [step,Comp.bindCertified_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    Comp.pure_cost,Comp.wordAdd_cost,readRetainedScalar_cost,readRetainedScalar_val,
    HandleBucketDrainState.drain_cost]
  change 4+(1+(16*(b.chain ⟨state.key,active⟩).length+2+(1+0)))=_
  omega

@[simp] theorem step_cursor (state : HandleBucketCollectionState b input) (active : state.key<k) :
    (step b input input_owned state active).val.transfer.cursor=
      state.transfer.cursor+(b.chain ⟨state.key,active⟩).length :=by
  simp only [step,Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,readRetainedScalar_val,
    HandleBucketDrainState.drain_cursor]
  rfl

theorem step_output_span (state : HandleBucketCollectionState b input) (active : state.key<k) :
    (step b input input_owned state active).val.transfer.output.span=state.transfer.output.span :=by
  simp only [step,Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,
    HandleBucketDrainState.drain_output_span]

theorem step_prefix (state : HandleBucketCollectionState b input) (active : state.key<k) :
    (step b input input_owned state active).val.transfer.output.cells.toList.take
        (step b input input_owned state active).val.transfer.cursor=
      state.transfer.output.cells.toList.take state.transfer.cursor++
        (b.chain ⟨state.key,active⟩).map (fun node=>input.cells[node.val]'(by rw [input.size_eq];exact node.isLt)) :=by
  simp only [step,Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,readRetainedScalar_val]
  rw [HandleBucketDrainState.drain_prefix]
  rfl

theorem step_progress (state : HandleBucketCollectionState b input) (active : state.key<k) :
    k-(step b input input_owned state active).val.key<k-state.key :=by
  rw [step_key]
  omega

noncomputable def collect (state : HandleBucketCollectionState b input) :
    Comp {result : HandleBucketCollectionState b input // result.key=k} :=
  (Comp.wordEq state.key k).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if stopped : selected=true then
      have ended : state.key=k :=by
        have test : decide (state.key=k)=true :=by
          simpa only [Comp.branchValue_val,Comp.wordEq_val] using comparison.symm.trans (selection.symm.trans stopped)
        exact of_decide_eq_true test
      Comp.pure ⟨state,ended⟩
    else
      have active : state.key<k :=by
        have different : state.key≠k :=by
          intro same
          apply stopped
          simpa only [Comp.branchValue_val,Comp.wordEq_val,same,decide_true] using selection.trans comparison
        have bound:=state.key_le
        omega
      (step b input input_owned state active).bindCertified fun next sameNext=>
      Comp.bind (Comp.emit .call ()) fun _=>collect next
termination_by k-state.key
decreasing_by rw [sameNext];exact step_progress b input input_owned state active
theorem collect_cost (state : HandleBucketCollectionState b input) :
    (collect b input input_owned state).cost=
      16*(b.remaining state.key).length+11*(k-state.key)+2 :=by
  rw [collect]
  simp only [Comp.bindCertified_cost,Comp.wordEq_cost,Comp.wordEq_val,
    Comp.branchValue_cost,Comp.branchValue_val]
  by_cases ended : state.key=k
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_cost,
      RetainedHandleBuckets.remaining_end,List.length_nil,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,step_cost]
    have active : state.key<k :=lt_of_le_of_ne state.key_le ended
    rw [collect_cost (step b input input_owned state active).val,step_key]
    have lengths:=congrArg List.length (RetainedHandleBuckets.remaining_step b ⟨state.key,active⟩)
    simp only [List.length_append] at lengths
    omega
termination_by k-state.key
decreasing_by exact step_progress b input input_owned state active

theorem collect_cursor (state : HandleBucketCollectionState b input) :
    (collect b input input_owned state).val.val.transfer.cursor=
      state.transfer.cursor+(b.remaining state.key).length :=by
  rw [collect]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.key=k
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.remaining_end,List.length_nil,Nat.add_zero]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.key<k :=lt_of_le_of_ne state.key_le ended
    rw [collect_cursor (step b input input_owned state active).val,step_cursor,step_key]
    have lengths:=congrArg List.length (RetainedHandleBuckets.remaining_step b ⟨state.key,active⟩)
    simp only [List.length_append] at lengths
    omega
termination_by k-state.key
decreasing_by exact step_progress b input input_owned state active

theorem collect_output_span (state : HandleBucketCollectionState b input) :
    (collect b input input_owned state).val.val.transfer.output.span=state.transfer.output.span :=by
  rw [collect]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.key=k
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.key<k :=lt_of_le_of_ne state.key_le ended
    rw [collect_output_span (step b input input_owned state active).val,step_output_span]
termination_by k-state.key
decreasing_by exact step_progress b input input_owned state active

theorem collect_prefix (state : HandleBucketCollectionState b input) :
    (collect b input input_owned state).val.val.transfer.output.cells.toList.take
        (collect b input input_owned state).val.val.transfer.cursor=
      state.transfer.output.cells.toList.take state.transfer.cursor++
        (b.remaining state.key).map (fun node=>input.cells[node.val]'(by rw [input.size_eq];exact node.isLt)) :=by
  rw [collect]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.key=k
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.remaining_end,List.map_nil,List.append_nil]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.key<k :=lt_of_le_of_ne state.key_le ended
    rw [collect_prefix (step b input input_owned state active).val,step_prefix,step_key]
    rw [RetainedHandleBuckets.remaining_step b ⟨state.key,active⟩,List.map_append,List.append_assoc]
termination_by k-state.key
decreasing_by exact step_progress b input input_owned state active

end HandleBucketCollectionState
end SSSP.Primitives
