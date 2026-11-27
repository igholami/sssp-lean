import SSSP.Routing.RetainedDijkstraExtractionInvariant

/-! Erased weighted remaining-work potential. Neither the sum nor the
mathematical weight function is evaluated by the instrumented driver. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def dijkstraRemainingWork {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (weight : Fin n→ℕ) (state : RetainedDijkstraState capacity n live) : ℕ :=
  ∑vertex : Fin n,if (readRetainedScalar state.settled state.settledOwned vertex).val then 0 else weight vertex

 theorem dijkstraRemainingWork_congr {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (weight : Fin n→ℕ) (left right : RetainedDijkstraState capacity n live)
    (same : left.settled=right.settled) : dijkstraRemainingWork weight left=dijkstraRemainingWork weight right :=by
  unfold dijkstraRemainingWork
  apply Finset.sum_congr rfl
  intro vertex _
  simp only [readRetainedScalar_val]
  rw [same]

 theorem dijkstraRemainingWork_extract {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (weight : Fin n→ℕ) (state : RetainedDijkstraState capacity n live)
    (invariant : state.QueueInvariant) (nonempty : state.heap.sizeWord≠0) :
    let out:=(state.extractReady nonempty).val
    dijkstraRemainingWork weight out.2.2+weight out.2.1=dijkstraRemainingWork weight state :=by
  let vertex:=(state.extractReady nonempty).val.2.1
  have wasFalse:=(state.extractReady_wasUnsettled invariant nonempty).2
  change (readRetainedScalar state.settled state.settledOwned vertex).val=false at wasFalse
  have nowTrue : (readRetainedScalar (state.extractReady nonempty).val.2.2.settled
      (state.extractReady nonempty).val.2.2.settledOwned vertex).val=true :=by
    rw [state.extractReady_settledRead]
    change (if vertex=vertex then true else _)=true
    simp
  dsimp only
  unfold dijkstraRemainingWork
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ vertex)]
  conv_rhs =>rw [←Finset.sum_erase_add _ _ (Finset.mem_univ vertex)]
  change (∑v∈Finset.univ.erase vertex,if (_ : Bool) then 0 else weight v)+_+weight vertex=
    (∑v∈Finset.univ.erase vertex,if (_ : Bool) then 0 else weight v)+_
  simp only [nowTrue,wasFalse,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro query member
  have different : vertex≠query :=Ne.symm (Finset.mem_erase.mp member).1
  rw [state.extractReady_settledRead,if_neg different]

 theorem countedHeap_size_le {n : ℕ} (heap : CountedFibHeap n) : heap.sizeWord≤n :=by
  have length:=heap.logicalView_nodup.length_le_card
  simp only [List.length_map,Fintype.card_fin] at length
  change (FibTree.entriesList heap.logicalView.roots).length≤n at length
  rw [FibTree.entriesList_length] at length
  change heap.logicalView.size≤n at length
  rw [heap.logicalView_size] at length
  exact length

end SSSP.Routing
