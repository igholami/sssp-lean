import SSSP.Primitives.HandleBucketSemantics

/-! A bucket is drained by reading its physical next-pointer column. The
mathematical chain is used only for progress, available-room and correctness
proofs; the loop never computes it to obtain a value or counter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure HandleBucketDrainState {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
    (b : RetainedHandleBuckets capacity n k live)
    (input : RetainedScalarArray capacity (Fin p) n) where
  position : ℕ
  position_le : position≤n
  output : RetainedScalarArray capacity (Fin p) n
  output_owned : ScalarArrayOwnership live output
  input_separate : input.span.Disjoint output.span
  next_separate : b.next.span.Disjoint output.span
  heads_separate : b.heads.span.Disjoint output.span
  cursor : ℕ
  room : cursor+(b.chainFrom position).length≤n

namespace HandleBucketDrainState
variable {capacity n k p : ℕ} {live : List (ScalarSpan capacity)}
variable (b : RetainedHandleBuckets capacity n k live)
variable (input : RetainedScalarArray capacity (Fin p) n)
variable (input_owned : ScalarArrayOwnership live input)

theorem cursor_lt (state : HandleBucketDrainState b input) (active : state.position<n) :
    state.cursor<n :=by
  have room:=state.room
  rw [show state.position=(⟨state.position,active⟩ : Fin n).val from rfl,
    RetainedHandleBuckets.chainFrom_node] at room
  simp only [List.length_cons] at room
  omega

/-- Inline one-node transfer, using the actual retained reads and write. -/
@[inline] noncomputable def advance (state : HandleBucketDrainState b input)
    (active : state.position<n) : Comp (HandleBucketDrainState b input) :=
  let node : Fin n:=⟨state.position,active⟩
  let slot_lt:=cursor_lt b input state active
  Comp.bind (readRetainedScalar input input_owned node) fun handle=>
  (writeRetainedScalar state.output state.output_owned ⟨state.cursor,slot_lt⟩ handle).bindCertified fun output sameOutput=>
  (readRetainedScalar b.next b.next_owned node).bindCertified fun following sameFollowing=>
  (Comp.wordAdd state.cursor 1).bindCertified fun cursor sameCursor=>
  Comp.pure {
    position:=following
    position_le:=by rw [sameFollowing,readRetainedScalar_val];exact b.next_le node
    output:=output
    output_owned:=by rw [sameOutput];exact writeRetainedScalar_owned _ _ _ _
    input_separate:=by simpa only [sameOutput,writeRetainedScalar_span] using state.input_separate
    next_separate:=by simpa only [sameOutput,writeRetainedScalar_span] using state.next_separate
    heads_separate:=by simpa only [sameOutput,writeRetainedScalar_span] using state.heads_separate
    cursor:=cursor
    room:=by
      rw [sameCursor,Comp.wordAdd_val,sameFollowing,readRetainedScalar_val]
      have room:=state.room
      rw [show state.position=node.val from rfl,RetainedHandleBuckets.chainFrom_node] at room
      simp only [List.length_cons] at room
      dsimp only [RetainedHandleBuckets.link] at room ⊢
      omega }

@[simp] theorem advance_cost (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).cost=13 :=by
  simp [advance,Comp.bindCertified_cost,readRetainedScalar_cost,writeRetainedScalar_cost]

@[simp] theorem advance_position (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).val.position=b.link ⟨state.position,active⟩ :=by
  simp only [advance,Comp.bind_val',Comp.bindCertified_val,Comp.pure_val,readRetainedScalar_val]

@[simp] theorem advance_cursor (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).val.cursor=state.cursor+1 :=by
  simp only [advance,Comp.bind_val',Comp.bindCertified_val,Comp.pure_val,Comp.wordAdd_val]

theorem advance_progress (state : HandleBucketDrainState b input) (active : state.position<n) :
    n-(advance b input input_owned state active).val.position<n-state.position :=by
  rw [advance_position]
  have progress:=b.advances ⟨state.position,active⟩
  have bounded:=b.next_le ⟨state.position,active⟩
  dsimp only [RetainedHandleBuckets.link] at *
  omega

theorem advance_chain (state : HandleBucketDrainState b input) (active : state.position<n) :
    (b.chainFrom (advance b input input_owned state active).val.position).length+1=
      (b.chainFrom state.position).length :=by
  rw [advance_position]
  simpa only [List.length_cons] using
    (congrArg List.length (RetainedHandleBuckets.chainFrom_node b ⟨state.position,active⟩)).symm

@[simp] theorem advance_output_span (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).val.output.span=state.output.span :=by
  simp only [advance,Comp.bind_val',Comp.bindCertified_val,Comp.pure_val,writeRetainedScalar_span]

theorem advance_output_cells (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).val.output.cells=
      state.output.cells.set state.cursor
        (input.cells[state.position]'(by rw [input.size_eq];exact active))
        (by rw [state.output.size_eq];exact cursor_lt b input state active) :=by
  simp only [advance,Comp.bind_val',Comp.bindCertified_val,Comp.pure_val,
    writeRetainedScalar_cells,readRetainedScalar_val]

theorem advance_prefix (state : HandleBucketDrainState b input) (active : state.position<n) :
    (advance b input input_owned state active).val.output.cells.toList.take
        (advance b input input_owned state active).val.cursor=
      state.output.cells.toList.take state.cursor++
        [input.cells[state.position]'(by rw [input.size_eq];exact active)] :=by
  rw [advance_cursor,advance_output_cells,Array.toList_set]
  rw [List.take_succ_eq_append_getElem (by
    simp only [List.length_set,Array.length_toList,state.output.size_eq]
    exact cursor_lt b input state active),List.take_set_of_le (le_refl _)]
  simp only [List.getElem_set_self]

/-- The guard chooses the path, and the returned next position drives recursion. -/
noncomputable def drain (state : HandleBucketDrainState b input) :
    Comp {result : HandleBucketDrainState b input // result.position=n} :=
  (Comp.wordEq state.position n).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if stopped : selected=true then
      have ended : state.position=n :=by
        have test : decide (state.position=n)=true :=by
          simpa only [Comp.branchValue_val,Comp.wordEq_val] using comparison.symm.trans (selection.symm.trans stopped)
        exact of_decide_eq_true test
      Comp.pure ⟨state,ended⟩
    else
      have active : state.position<n :=by
        have different : state.position≠n :=by
          intro same
          apply stopped
          simpa only [Comp.branchValue_val,Comp.wordEq_val,same,decide_true] using selection.trans comparison
        have bound:=state.position_le
        omega
      (advance b input input_owned state active).bindCertified fun next sameNext=>
      Comp.bind (Comp.emit .call ()) fun _=>drain next
termination_by n-state.position
decreasing_by
  rw [sameNext]
  exact advance_progress b input input_owned state active
theorem drain_cost (state : HandleBucketDrainState b input) :
    (drain b input input_owned state).cost=16*(b.chainFrom state.position).length+2 :=by
  rw [drain]
  simp only [Comp.bindCertified_cost,Comp.wordEq_cost,Comp.wordEq_val,
    Comp.branchValue_cost,Comp.branchValue_val]
  by_cases ended : state.position=n
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_cost,
      RetainedHandleBuckets.chainFrom_sentinel,List.length_nil,Nat.mul_zero]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,advance_cost]
    have active : state.position<n :=lt_of_le_of_ne state.position_le ended
    have rest:=drain_cost (advance b input input_owned state active).val
    have chain:=advance_chain b input input_owned state active
    rw [rest]
    omega
termination_by n-state.position
decreasing_by exact advance_progress b input input_owned state active

theorem drain_cursor (state : HandleBucketDrainState b input) :
    (drain b input input_owned state).val.val.cursor=
      state.cursor+(b.chainFrom state.position).length :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.position=n
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.chainFrom_sentinel,List.length_nil,Nat.add_zero]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.position<n :=lt_of_le_of_ne state.position_le ended
    have rest:=drain_cursor (advance b input input_owned state active).val
    rw [rest,advance_cursor]
    have chain:=advance_chain b input input_owned state active
    omega
termination_by n-state.position
decreasing_by exact advance_progress b input input_owned state active

theorem drain_output_span (state : HandleBucketDrainState b input) :
    (drain b input input_owned state).val.val.output.span=state.output.span :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.position=n
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.position<n :=lt_of_le_of_ne state.position_le ended
    rw [drain_output_span (advance b input input_owned state active).val,advance_output_span]
termination_by n-state.position
decreasing_by exact advance_progress b input input_owned state active

theorem drain_prefix (state : HandleBucketDrainState b input) :
    (drain b input input_owned state).val.val.output.cells.toList.take
        (drain b input input_owned state).val.val.cursor=
      state.output.cells.toList.take state.cursor++
        (b.chainFrom state.position).map (fun node=>input.cells[node.val]'(by rw [input.size_eq];exact node.isLt)) :=by
  rw [drain]
  simp only [Comp.bindCertified_val,Comp.wordEq_val,Comp.branchValue_val]
  by_cases ended : state.position=n
  · simp only [ended,decide_true,↓reduceDIte,Comp.pure_val,
      RetainedHandleBuckets.chainFrom_sentinel,List.map_nil,List.append_nil]
  · simp only [ended,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.bindCertified_val,Comp.bind_val',Comp.emit_val]
    have active : state.position<n :=lt_of_le_of_ne state.position_le ended
    rw [drain_prefix (advance b input input_owned state active).val,advance_prefix,advance_position]
    rw [RetainedHandleBuckets.chainFrom_node b ⟨state.position,active⟩]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]
termination_by n-state.position
decreasing_by exact advance_progress b input input_owned state active

end HandleBucketDrainState
end SSSP.Primitives
