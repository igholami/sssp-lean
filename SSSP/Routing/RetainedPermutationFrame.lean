import SSSP.Routing.RetainedPermutationTailShuffle

/-! A frame returns current readable permutation columns and actual immutable
span/cursor receipts. The identity-array snapshots used in the initialization
proof are not returned as readable arrays after mutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure RetainedPermutationFrame {capacity : ℕ} (n : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  firstSpan : ScalarSpan capacity
  secondSpan : ScalarSpan capacity
  after : ScalarArena capacity
  permutation : RetainedPermutation capacity n (secondSpan::firstSpan::live)
  first_header : firstSpan.header=before.cursor
  first_length : firstSpan.length=n
  second_header : secondSpan.header=firstSpan.limit
  second_length : secondSpan.length=n
  after_cursor : after.cursor=secondSpan.limit
  old_before : ∀span∈live,span.limit≤firstSpan.header
  disjoint : (secondSpan::firstSpan::live).Pairwise ScalarSpan.Disjoint

theorem RetainedPermutationFrame.cursor_eq {capacity n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (frame : RetainedPermutationFrame n before live) : frame.after.cursor=before.cursor+6+2*n :=by
  rw [frame.after_cursor,frame.secondSpan.limit_eq,frame.secondSpan.payload_eq,frame.second_length,
    frame.second_header,frame.firstSpan.limit_eq,frame.firstSpan.payload_eq,frame.first_header,frame.first_length]
  ring

theorem RetainedPermutationFrame.bounded {capacity n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (frame : RetainedPermutationFrame n before live) :
    ∀span∈frame.secondSpan::frame.firstSpan::live,span.limit≤frame.after.cursor :=by
  intro span member
  rcases List.mem_cons.mp member with second|remaining
  · subst span;rw [frame.after_cursor]
  rcases List.mem_cons.mp remaining with first|old
  · subst span
    have header:=frame.second_header
    have payload:=frame.secondSpan.payload_eq
    have limit:=frame.secondSpan.limit_eq
    rw [frame.after_cursor]
    omega
  · have prior:=frame.old_before span old
    have firstPayload:=frame.firstSpan.payload_eq
    have firstLimit:=frame.firstSpan.limit_eq
    have header:=frame.second_header
    have payload:=frame.secondSpan.payload_eq
    have limit:=frame.secondSpan.limit_eq
    rw [frame.after_cursor]
    omega

noncomputable def sampleRetainedPermutationFrame {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) (addressFits : capacity<2^W) :
    LVComp (RetainedPermutationFrame n before live) :=
  let initialized:=buildRetainedIdentityPermutation before live bounded disjoint n space
  let range:=buildPreparedFixedUniformRange W n (permutationRange_fits_of_capacity before n space addressFits)
  LVComp.seq (LVComp.ofComp (⟨(),initialized.trace++range.trace⟩ : Comp Unit)) fun _=>
    LVComp.seq (shuffleRetainedPermutationTail initialized.val.cache n (le_refl n) range.val) fun cache=>
      LVComp.ofComp (Comp.pure {
        firstSpan:=initialized.val.first.table.span
        secondSpan:=initialized.val.second.table.span
        after:=initialized.val.second.after
        permutation:=cache
        first_header:=initialized.val.first.header_eq
        first_length:=initialized.val.first.table.span_length_eq
        second_header:=initialized.val.second.header_eq.trans initialized.val.first.cursor_eq
        second_length:=initialized.val.second.table.span_length_eq
        after_cursor:=initialized.val.second.cursor_eq
        old_before:=initialized.val.first.old_before
        disjoint:=initialized.val.second.owned.2 })

theorem sampleRetainedPermutationFrame_expectedCost {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) (addressFits : capacity<2^W) :
    LVComp.expectedCost (sampleRetainedPermutationFrame before live bounded disjoint n space addressFits)≤
      128*(n+1:ENNReal) :=by
  have initialCost:=buildRetainedIdentityPermutation_cost before live bounded disjoint n space
  have rangeCost:=buildPreparedFixedUniformRange_cost W n (permutationRange_fits_of_capacity before n space addressFits)
  have logBound : Nat.clog 2 n≤n :=Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
  have setup : (buildRetainedIdentityPermutation before live bounded disjoint n space).cost+
      (buildPreparedFixedUniformRange W n (permutationRange_fits_of_capacity before n space addressFits)).cost≤26*n+45 :=by omega
  unfold sampleRetainedPermutationFrame
  apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (26*(n:ENNReal)+45) (51*(n:ENNReal)+2)
    (fun _ _=>trivial) ?_ ?_) ?_
  · rw [LVComp.ofComp_expectedCost]
    change (((buildRetainedIdentityPermutation before live bounded disjoint n space).trace++
      (buildPreparedFixedUniformRange W n (permutationRange_fits_of_capacity before n space addressFits)).trace).length:ENNReal)≤_
    rw [List.length_append]
    exact_mod_cast setup
  · intro _ _
    apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (51*(n:ENNReal)+2) 0
      (fun _ _=>trivial) (shuffleRetainedPermutationTail_expectedCost _ _ _ _) ?_) (by simp)
    intro cache _
    simp [LVComp.ofComp_expectedCost]
  · push_cast
    calc 26*(n:ENNReal)+45+(51*(n:ENNReal)+2)=77*(n:ENNReal)+47 :=by ring
         _≤128*(n:ENNReal)+128 :=by gcongr <;>norm_num
         _=128*((n:ENNReal)+1) :=by ring

theorem sampleRetainedPermutationFrame_valueLaw {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity) (addressFits : capacity<2^W) :
    (valPMF (sampleRetainedPermutationFrame before live bounded disjoint n space addressFits)).bind
      (fun frame=>PMF.pure frame.permutation.asEquiv)=uniformPermPMF n :=by
  unfold sampleRetainedPermutationFrame
  rw [valPMF_seq,valPMF_ofComp,PMF.pure_bind,valPMF_seq,PMF.bind_bind]
  simp only [valPMF_ofComp,Comp.pure_val,PMF.pure_bind]
  have law:=shuffleRetainedPermutationTail_valueLaw
    (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache n (le_refl n)
    (buildPreparedFixedUniformRange W n (permutationRange_fits_of_capacity before n space addressFits)).val
  have identity : (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache.asEquiv=1 :=
    buildRetainedIdentityPermutation_val before live bounded disjoint n space
  simp only [identity,mul_one] at law
  change _=(uniformPermPMF n)
  rw [show valPMF (fisherYatesDown n n (le_refl n))=uniformPermPMF n from valPMF_uniformPerm n] at law
  exact law.trans (uniformPermPMF_inverse n)

end SSSP.Routing
