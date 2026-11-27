import SSSP.Primitives.RetainedIncidenceSemantics

/-! Ordinary finite-sum lemmas for the actual incidence lists: their total
length is exactly the constructed handle count, hence twice the edge count. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

theorem finRange_filter_fiber_lengths {rows keys : ℕ} (f : Fin rows→Fin keys) :
    (∑key : Fin keys,((List.finRange rows).filter (fun row=>decide (f row=key))).length)=rows :=by
  have lengthCard (key : Fin keys) :
      ((List.finRange rows).filter (fun row=>decide (f row=key))).length=
        (Finset.univ.filter (fun row : Fin rows=>f row=key)).card :=by
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext row
    simp
  simp_rw [lengthCard]
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin rows)) (Finset.univ : Finset (Fin keys)) f

theorem buildRetainedIncidences_total_work {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) :
    (∑key : Fin (buildRetainedIncidences input space).val.nodeCountWord,
      ((buildRetainedIncidences input space).val.buckets.chain key).length)=2*G.m :=by
  let output:=(buildRetainedIncidences input space).val
  let keyOf : Fin output.handleCountWord→Fin output.nodeCountWord :=fun handle=>
    Fin.cast output.nodeCount_eq.symm (incidenceSourceSpec output.handleCount_eq handle)
  have chains (key : Fin output.nodeCountWord) : output.buckets.chain key=
      (List.finRange output.handleCountWord).filter (fun handle=>decide (keyOf handle=key)) :=by
    have actual:=buildRetainedIncidences_chain input space (Fin.cast output.nodeCount_eq key)
    have roundTrip : Fin.cast output.nodeCount_eq.symm (Fin.cast output.nodeCount_eq key)=key :=Fin.ext rfl
    change output.buckets.chain (Fin.cast output.nodeCount_eq.symm (Fin.cast output.nodeCount_eq key))=_ at actual
    rw [roundTrip] at actual
    rw [actual]
    congr 1
    funext handle
    simp only [keyOf,Fin.ext_iff,Fin.val_cast]
  change (∑key : Fin output.nodeCountWord,(output.buckets.chain key).length)=2*G.m
  calc
    (∑key : Fin output.nodeCountWord,(output.buckets.chain key).length)=
        ∑key : Fin output.nodeCountWord,
          ((List.finRange output.handleCountWord).filter (fun handle=>decide (keyOf handle=key))).length :=by
      apply Finset.sum_congr rfl
      intro key _
      rw [chains]
    _=output.handleCountWord :=finRange_filter_fiber_lengths keyOf
    _=2*G.m :=output.handleCount_eq
end SSSP.Primitives
