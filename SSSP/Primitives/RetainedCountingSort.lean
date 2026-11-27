import SSSP.Primitives.RetainedCountingSortInto

/-! Allocate the returned sorting column before private bucket scratch. Only
scalar record IDs escape. The completed output keeps its original span; scratch
is released with an explicit permission for the complete surviving inventory.
`length` and `keyCount` are supplied size registers, not recomputed type bounds.
Callers supply read-only retained key readers (the concrete getter bodies are
audited and their operation bounds discharged at those call sites). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedSortAllocation {capacity : ℕ} (p length : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  output : RetainedScalarArray capacity (Fin p) length
  owned : ScalarArrayOwnership (output.span::live) output
  header_eq : output.span.header=before.cursor
  cursor_eq : after.cursor=output.span.limit
  old_before : ∀span∈live,span.limit≤output.span.header

private def initializeEmptyHandleColumn {capacity p length : ℕ} (empty : length=0)
    (_span : ScalarSpan capacity) (_same : _span.length=length) :
    Comp (InitializedScalarArray (Fin p) length) :=
  Comp.pure {
    cells:=#[]
    size_eq:=by simpa only [Array.size_empty] using empty.symm
    initialized:=by
      refine ⟨rfl,by rw [empty];rfl,?_⟩
      intro i hi
      omega }

noncomputable def retainedCountingSort {capacity p : ℕ} (length keyCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length)
    (input_owned : ScalarArrayOwnership live input)
    (readKey : Fin p→Comp (Fin keyCount))
    (space : before.cursor+3+length+3+keyCount+3+length≤capacity) :
    Comp (RetainedSortAllocation p length before live) :=by
  let guard:=Comp.wordZeroGuard length
  if stopped : guard.val.val=true then
    have empty : length=0 :=by
      have same:=guard.val.property
      rw [stopped] at same
      exact of_decide_eq_true same.symm
    let call:=Comp.emit .call ()
    let allocation:=allocateRetainedScalarArray (.index p) before live bounded disjoint length
      (by omega) (initializeEmptyHandleColumn empty)
    let result : RetainedSortAllocation p length before live := {
      after:=allocation.val.after
      output:=allocation.val.table
      owned:=allocation.val.owned
      header_eq:=allocation.val.header_eq
      cursor_eq:=allocation.val.cursor_eq
      old_before:=allocation.val.old_before }
    exact ⟨result,guard.trace++call.trace++allocation.trace⟩
  else
    have positive : 0<length :=by
      have different : length≠0 :=fun empty=>stopped (by rw [guard.val.property,empty];rfl)
      omega
    let first:=readRetainedScalar input input_owned ⟨0,positive⟩
    let targetCall:=Comp.emit .call ()
    let target:=initializeRetainedScalarArray (.index p) first.val before live bounded disjoint length (by omega)
    have targetCursor : target.val.after.cursor=before.cursor+3+length :=by
      rw [target.val.cursor_eq,target.val.table.span.limit_eq,target.val.table.span.payload_eq,
        target.val.header_eq,target.val.table.span_length_eq]
    have targetBounded : ∀span∈target.val.table.span::live,span.limit≤target.val.after.cursor :=by
      intro span member
      rcases List.mem_cons.mp member with same|old
      · subst span;exact target.val.cursor_eq.symm.le
      · have h:=bounded span old
        rw [targetCursor]
        omega
    let checkpoint:=checkpointScalarArena target.val.after
    let bucketCall:=Comp.emit .call ()
    let buckets:=allocateRetainedBuckets length keyCount target.val.after (target.val.table.span::live)
      targetBounded target.val.owned.2 (by rw [targetCursor];exact space)
    have sourceOwned : ScalarArrayOwnership (target.val.table.span::live) input :=
      target.val.preserveOwnership input input_owned
    have sourceSeparate : input.span.Disjoint target.val.table.span :=
      Or.inl (target.val.old_before input.span input_owned.1)
    let sortCall:=Comp.emit .call ()
    let sorted:=retainedCountingSortInto buckets.val input sourceOwned target.val.table target.val.owned sourceSeparate readKey
    have outputSpan : sorted.val.span=target.val.table.span :=
      retainedCountingSortInto_span _ _ _ _ _ _ _
    have oldCheckpoint : checkpoint.val.saved≤buckets.val.after.cursor :=by
      rw [checkpointScalarArena_saved,buckets.val.cursor_eq]
      omega
    have permission : ScalarReleasePermit (sorted.val.span::live) checkpoint.val :=by
      intro span member
      rw [checkpointScalarArena_saved]
      rcases List.mem_cons.mp member with same|old
      · subst span;rw [outputSpan,←target.val.cursor_eq]
      · have h:=targetBounded span (List.mem_cons_of_mem _ old)
        exact h
    let restored:=restoreScalarArena buckets.val.after checkpoint.val oldCheckpoint
      (sorted.val.span::live) permission
    let result : RetainedSortAllocation p length before live := {
      after:=restored.val
      output:=sorted.val
      owned:=by
        unfold ScalarArrayOwnership
        rw [outputSpan]
        exact target.val.owned
      header_eq:=by rw [outputSpan];exact target.val.header_eq
      cursor_eq:=by rw [restoreScalarArena_cursor,checkpointScalarArena_saved,outputSpan];exact target.val.cursor_eq
      old_before:=by intro span member;rw [outputSpan];exact target.val.old_before span member }
    exact ⟨result,guard.trace++first.trace++targetCall.trace++target.trace++checkpoint.trace++
      bucketCall.trace++buckets.trace++sortCall.trace++sorted.trace++restored.trace⟩
theorem retainedCountingSort_cost {capacity p : ℕ} (length keyCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readKey : Fin p→Comp (Fin keyCount))
    (space : before.cursor+3+length+3+keyCount+3+length≤capacity)
    (B : ℕ) (reader : ∀handle,(readKey handle).cost≤B) :
    (retainedCountingSort length keyCount before live bounded disjoint input input_owned readKey space).cost≤
      (B+54)*length+19*keyCount+80 :=by
  have intoBound : ∀{cursor : ScalarArena capacity} {inventory : List (ScalarSpan capacity)}
      (a : RetainedBucketAllocation length keyCount cursor inventory)
      (src : RetainedScalarArray capacity (Fin p) length) (sp : ScalarArrayOwnership inventory src)
      (dst : RetainedScalarArray capacity (Fin p) length) (dp : ScalarArrayOwnership inventory dst)
      (sep : src.span.Disjoint dst.span),
      (retainedCountingSortInto a src sp dst dp sep readKey).cost≤(B+38)*length+11*keyCount+8 :=
    fun a src sp dst dp sep=>retainedCountingSortInto_cost a src sp dst dp sep readKey B reader
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  unfold retainedCountingSort
  dsimp only
  split_ifs with stopped
  · simp only [Comp.cost,List.length_append]
    simp only [asCost,Comp.wordZeroGuard_cost,Comp.emit_cost,allocateRetainedScalarArray_cost,
      initializeEmptyHandleColumn,Comp.pure_cost]
    nlinarith
  · simp only [Comp.cost,List.length_append]
    simp only [asCost,Comp.wordZeroGuard_cost,readRetainedScalar_cost,Comp.emit_cost,
      initializeRetainedScalarArray_cost,checkpointScalarArena_cost,allocateRetainedBuckets_cost,
      restoreScalarArena_cost]
    simp only [Nat.add_mul,Nat.mul_add] at intoBound ⊢
    grind only
theorem retainedCountingSort_contents {capacity p : ℕ} (length keyCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readKey : Fin p→Comp (Fin keyCount))
    (space : before.cursor+3+length+3+keyCount+3+length≤capacity) :
    (retainedCountingSort length keyCount before live bounded disjoint input input_owned readKey space).val.output.cells.toList=
      (countingSort keyCount (fun handle=>(readKey handle).val) input.cells.toList).val :=by
  unfold retainedCountingSort
  dsimp only
  split_ifs with stopped
  · have empty : length=0 :=by
      have same:=(Comp.wordZeroGuard length).val.property
      rw [stopped] at same
      exact of_decide_eq_true same.symm
    have noInput : input.cells.toList=[] :=by
      apply List.eq_nil_iff_length_eq_zero.mpr
      rw [Array.length_toList,input.size_eq,empty]
    change []=(countingSort keyCount (fun handle=>(readKey handle).val) input.cells.toList).val
    rw [noInput,countingSort_reference_value]
    simp
  · simp only [retainedCountingSortInto_contents]
end SSSP.Primitives
