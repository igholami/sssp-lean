import SSSP.Routing.RetainedPermutationShuffle

/-! Iterative Fisher--Yates: swap immediately, then make a tail transition.
No random index or deferred swap is retained in an unbounded continuation
stack. The only loop state is the fixed scalar permutation/range descriptors.
The resulting permutation is the inverse of the standard reference shuffle,
which has the same uniform distribution. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def shuffleRetainedPermutationTail {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n)
    (range : PreparedFixedUniformRange W k) : LVComp (RetainedPermutation capacity n live) :=
  LVComp.seq (LVComp.ofComp (Comp.wordZeroGuard k)) fun guard=>
  if stopped : guard.val=true then LVComp.ofComp (Comp.pure initial) else
    have positive : 0<k :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let successor : PreparedFixedUniformRange W ((k-1)+1):=
      (show k=(k-1)+1 by omega) ▸ range
    LVComp.seq (preparedFixedUniformFin range positive) fun r=>
    LVComp.seq (LVComp.ofComp (decrementPreparedFixedUniformRange successor)) fun next=>
    LVComp.seq (LVComp.ofComp (initial.swap ⟨next.size,by rw [next.size_eq];omega⟩
      ⟨r.val,by have:=r.isLt;omega⟩)) fun updated=>
    LVComp.seq (LVComp.ofComp (Comp.emit .call ())) fun _=>
      shuffleRetainedPermutationTail updated next.size
        (by rw [next.size_eq];omega) (next.size_eq.symm ▸ next)
termination_by k
decreasing_by rw [next.size_eq];omega

theorem shuffleRetainedPermutationTail_expectedCost {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n)
    (range : PreparedFixedUniformRange W k) :
    LVComp.expectedCost (shuffleRetainedPermutationTail initial k hk range)≤51*(k:ENNReal)+2 :=by
  induction k using Nat.strong_induction_on generalizing initial with
  | h k ih=>
    rw [shuffleRetainedPermutationTail]
    cases k with
    | zero=>
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 2 0 (fun _ _=>trivial)
        (by simp [LVComp.ofComp_expectedCost]) ?_) (by norm_num)
      intro guard _
      have stopped : guard.val=true :=by rw [guard.property];rfl
      simp only [stopped,↓reduceDIte,LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero,le_refl]
    | succ k=>
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 2 (49+51*(k:ENNReal)+2)
        (fun _ _=>trivial) (by simp [LVComp.ofComp_expectedCost]) ?_) ?_
      · intro guard _
        have stopped : ¬guard.val=true :=by rw [guard.property];simp
        rw [dif_neg stopped]
        apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 14 (35+51*(k:ENNReal)+2)
          (fun _ _=>trivial) (preparedFixedUniformFin_expectedCost range (by omega)) ?_) (by ring_nf;exact le_rfl)
        intro r _
        apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 10 (25+51*(k:ENNReal)+2)
          (fun _ _=>trivial) (by norm_num [LVComp.ofComp_expectedCost,decrementPreparedFixedUniformRange_cost]) ?_) (by ring_nf;exact le_rfl)
        intro next _
        apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 24 (1+51*(k:ENNReal)+2)
          (fun _ _=>trivial) (by simp [LVComp.ofComp_expectedCost]) ?_) (by ring_nf;exact le_rfl)
        intro updated _
        apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 1 (51*(k:ENNReal)+2)
          (fun _ _=>trivial) (by simp [LVComp.ofComp_expectedCost]) ?_) (by ring_nf;exact le_rfl)
        intro _ _
        have bound:=ih next.size (by rw [next.size_eq];omega) updated
          (by rw [next.size_eq];omega) (next.size_eq.symm ▸ next)
        simpa only [next.size_eq,Nat.add_sub_cancel] using bound
      · push_cast
        ring_nf
        exact le_rfl

theorem shuffleRetainedPermutationTail_valueLaw {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n)
    (range : PreparedFixedUniformRange W k) :
    (valPMF (shuffleRetainedPermutationTail initial k hk range)).bind (fun cache=>PMF.pure cache.asEquiv)=
      (valPMF (fisherYatesDown n k hk)).bind (fun σ=>PMF.pure (σ⁻¹*initial.asEquiv)) :=by
  induction k using Nat.strong_induction_on generalizing initial with
  | h k ih=>
    cases k with
    | zero=>
      rw [shuffleRetainedPermutationTail,fisherYatesDown]
      simp only [valPMF_seq,valPMF_ofComp,Comp.wordZeroGuard_val,decide_true,PMF.pure_bind,
        ↓reduceDIte,Comp.pure_val,inv_one,one_mul]
    | succ k=>
      rw [shuffleRetainedPermutationTail,fisherYatesDown]
      simp only [valPMF_seq,valPMF_ofComp,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
        and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Nat.add_sub_cancel,PMF.pure_bind,
        Comp.emit_val,PMF.bind_bind,RetainedPermutation.swap_val]
      rw [preparedFixedUniformFin_valueLaw,valPMF_uniformFinLV]
      congr 1
      funext r
      let next:=(decrementPreparedFixedUniformRange range).val
      have anyNext (candidate : PreparedFixedUniformRange W k) (cache : RetainedPermutation capacity n live) :
          (valPMF (shuffleRetainedPermutationTail cache candidate.size
            (by rw [candidate.size_eq];omega) (candidate.size_eq.symm ▸ candidate))).bind
            (fun out=>PMF.pure out.asEquiv)=
          (valPMF (fisherYatesDown n k (by omega))).bind (fun σ=>PMF.pure (σ⁻¹*cache.asEquiv)) :=by
        cases candidate with
        | mk inner mask maskEq fits=>
          cases inner with
          | mk size hs power powerEq=>
            subst size
            exact ih k (by omega) cache (by omega) ⟨⟨k,rfl,power,powerEq⟩,mask,maskEq,fits⟩
      have law:=anyNext next (initial.swap ⟨next.size,by rw [next.size_eq];omega⟩
        ⟨r.val,by have:=r.isLt;omega⟩).val
      have indexEq : (⟨next.size,by rw [next.size_eq];omega⟩ : Fin n)=⟨k,by omega⟩ :=Fin.ext next.size_eq
      dsimp only [next] at law indexEq
      simp only [indexEq,Comp.emitN_val,mul_inv_rev,Equiv.swap_inv,mul_assoc]
      simpa only [RetainedPermutation.swap_val,indexEq,mul_inv_rev,Equiv.swap_inv,mul_assoc,
        PMF.bind_bind,PMF.pure_bind] using law

theorem uniformPermPMF_inverse (n : ℕ) :
    (uniformPermPMF n).bind (fun σ=>PMF.pure σ⁻¹)=uniformPermPMF n :=by
  ext π
  rw [PMF.bind_apply,tsum_eq_single π⁻¹]
  · simp [PMF.pure_apply]
  · intro σ different
    have missing : π≠σ⁻¹ :=by
      intro same
      apply different
      have inverse:=congrArg Inv.inv same
      simpa using inverse.symm
    simp [PMF.pure_apply,missing]

end SSSP.Routing
