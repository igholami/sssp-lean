import SSSP.Primitives.RetainedBucketCorrectness

/-! Stable counting sort into a disjoint retained scalar-handle column. Key
callbacks execute inside the actual insertion loop, retaining their traces.
The output is produced by pointer-column traversal, never native flattening. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def retainedCountingSortInto {capacity n k p : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (allocation : RetainedBucketAllocation n k before live)
    (input : RetainedScalarArray capacity (Fin p) n) (input_owned : ScalarArrayOwnership live input)
    (output : RetainedScalarArray capacity (Fin p) n) (output_owned : ScalarArrayOwnership live output)
    (separate : input.span.Disjoint output.span)
    (readKey : Fin p→Comp (Fin k)) : Comp (RetainedScalarArray capacity (Fin p) n) :=by
  let inventory:=allocation.next.span::allocation.heads.span::live
  have sourceOwned : ScalarArrayOwnership inventory input :=
    ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input_owned.1),allocation.next_owned.2⟩
  have destinationOwned : ScalarArrayOwnership inventory output :=
    ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ output_owned.1),allocation.next_owned.2⟩
  let getKey : Fin n→Comp (Fin k):=fun node=>
    Comp.bind (readRetainedScalar input sourceOwned node) fun handle=>
      Comp.invoke (fun _=>readKey handle)
  let buildCall:=Comp.emit .call ()
  let built:=RetainedHandleBuckets.build getKey n (le_refl _) allocation.buckets allocation.headsAbove
  have spans:=RetainedHandleBuckets.build_spans getKey n (le_refl _) allocation.buckets allocation.headsAbove
  have headSeparate : built.val.heads.span.Disjoint output.span :=by
    rw [spans.1]
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp allocation.next_owned.2).2).1 output.span output_owned.1
  have nextSeparate : built.val.next.span.Disjoint output.span :=by
    rw [spans.2]
    exact (List.pairwise_cons.mp allocation.next_owned.2).1 output.span (List.mem_cons_of_mem _ output_owned.1)
  let writeCall:=Comp.emit .call ()
  let written:=writeRetainedBuckets built.val input sourceOwned output destinationOwned separate
    nextSeparate headSeparate (allocation.built_length getKey)
  exact ⟨written.val,buildCall.trace++built.trace++writeCall.trace++written.trace⟩

section Properties
variable {capacity n k p : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
variable (allocation : RetainedBucketAllocation n k before live)
variable (input : RetainedScalarArray capacity (Fin p) n) (input_owned : ScalarArrayOwnership live input)
variable (output : RetainedScalarArray capacity (Fin p) n) (output_owned : ScalarArrayOwnership live output)
variable (separate : input.span.Disjoint output.span) (readKey : Fin p→Comp (Fin k))

theorem retainedCountingSortInto_span :
    (retainedCountingSortInto allocation input input_owned output output_owned separate readKey).val.span=output.span :=by
  simp only [retainedCountingSortInto,writeRetainedBuckets_span]

theorem retainedCountingSortInto_cost (B : ℕ) (reader : ∀handle,(readKey handle).cost≤B) :
    (retainedCountingSortInto allocation input input_owned output output_owned separate readKey).cost≤
      (B+38)*n+11*k+8 :=by
  unfold retainedCountingSortInto
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,Comp.emit_cost,writeRetainedBuckets_cost]
  have body : ∀node : Fin n,
      (Comp.bind (readRetainedScalar input
        (show ScalarArrayOwnership (allocation.next.span::allocation.heads.span::live) input from
          ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ input_owned.1),allocation.next_owned.2⟩) node)
        (fun handle=>Comp.invoke (fun _=>readKey handle))).cost≤B+5 :=by
    intro node
    simp only [Comp.bind_cost',readRetainedScalar_cost,readRetainedScalar_val,Comp.invoke_cost]
    have h:=reader (input.cells[node.val]'(by rw [input.size_eq];exact node.isLt))
    omega
  have build:=RetainedHandleBuckets.build_cost _ (B+5) body n (le_refl _) allocation.buckets allocation.headsAbove
  nlinarith

theorem retainedCountingSortInto_contents :
    (retainedCountingSortInto allocation input input_owned output output_owned separate readKey).val.cells.toList=
      (countingSort k (fun handle=>(readKey handle).val) input.cells.toList).val :=by
  unfold retainedCountingSortInto
  rw [writeRetainedBuckets_contents,RetainedBucketAllocation.built_remaining]
  have h:=countingSort_reference_map k (fun handle=>(readKey handle).val)
    (fun node : Fin n=>input.cells[node.val]'(by rw [input.size_eq];exact node.isLt)) (List.finRange n)
  rw [retainedArray_indices_toList] at h
  simpa only [Comp.bind_val',readRetainedScalar_val,Comp.invoke_val] using h
end Properties
end SSSP.Primitives
