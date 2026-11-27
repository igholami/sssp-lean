import SSSP.Routing.RetainedPermutation
import SSSP.Primitives.PreparedFixedUniformRange

/-! Fisher--Yates over retained scalar columns. Primitive compositions and
monadic continuations are inline blocks; the recursive algorithm invocation
is explicitly charged. The decremented range's returned size is the next loop
counter, so there is no free native predecessor calculation. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private noncomputable def shuffleRetainedPermutationReference {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) :
    (k : ℕ)→k≤n→PreparedFixedUniformRange W k→LVComp (RetainedPermutation capacity n live)
  | 0,_,_=>LVComp.ofComp ⟨initial,[.wordCmp,.branch]⟩
  | k+1,hk,range=>
    LVComp.seq (LVComp.ofComp (⟨(),[.wordCmp,.branch]⟩ : Comp Unit)) fun _=>
    LVComp.seq (preparedFixedUniformFin range (Nat.succ_pos k)) fun r=>
    LVComp.seq (LVComp.ofComp (decrementPreparedFixedUniformRange range)) fun next=>
    LVComp.seq (LVComp.ofComp (Comp.emit .call ())) fun _=>
    LVComp.seq (shuffleRetainedPermutationReference initial next.size
      (by rw [next.size_eq];omega) (next.size_eq.symm ▸ next)) fun permutation=>
      LVComp.ofComp (permutation.swap ⟨next.size,by rw [next.size_eq];omega⟩
        ⟨r.val,by have :=r.isLt;omega⟩)
termination_by k _ _=>k
decreasing_by rw [next.size_eq];omega

theorem shuffleRetainedPermutationReference_expectedCost {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) : ∀(k : ℕ) (hk : k≤n) (range : PreparedFixedUniformRange W k),
    LVComp.expectedCost (shuffleRetainedPermutationReference initial k hk range)≤51*(k:ENNReal)+2 :=by
  intro k
  induction k with
  | zero=>intro hk range;simp [shuffleRetainedPermutationReference,LVComp.ofComp_expectedCost,Comp.cost]
  | succ k ih=>
    intro hk range
    rw [shuffleRetainedPermutationReference]
    apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 2 (49+51*(k:ENNReal)+2)
      (fun _ _=>trivial) (by simp [LVComp.ofComp_expectedCost,Comp.cost]) ?_) ?_
    · intro _ _
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 14 (35+51*(k:ENNReal)+2)
        (fun _ _=>trivial) (preparedFixedUniformFin_expectedCost range (Nat.succ_pos k)) ?_) (by ring_nf;exact le_rfl)
      intro r _
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 10 (25+51*(k:ENNReal)+2)
        (fun _ _=>trivial) (by norm_num [LVComp.ofComp_expectedCost,decrementPreparedFixedUniformRange_cost]) ?_) (by ring_nf;exact le_rfl)
      intro next _
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 1 (24+51*(k:ENNReal)+2)
        (fun _ _=>trivial) (by simp [LVComp.ofComp_expectedCost]) ?_) (by ring_nf;exact le_rfl)
      intro _ _
      have rest : LVComp.expectedCost (shuffleRetainedPermutationReference initial next.size
          (by rw [next.size_eq];omega) (next.size_eq.symm ▸ next))≤51*(k:ENNReal)+2 :=by
        cases next with
        | mk inner mask maskEq fits=>
          cases inner with
          | mk size hs B hB=>
            subst size
            exact ih (by omega) ⟨⟨k,rfl,B,hB⟩,mask,maskEq,fits⟩
      apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (51*(k:ENNReal)+2) 24
        (fun _ _=>trivial) ?_ (fun permutation _=>by simp [LVComp.ofComp_expectedCost])) (by ring_nf;exact le_rfl)
      exact rest
    · push_cast
      ring_nf
      exact le_rfl

/-- Forgetting the retained columns gives exactly the Fisher--Yates value law;
the algorithm retains its arrays and their permissions for subsequent reads. -/
theorem shuffleRetainedPermutationReference_valueLaw {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) : ∀(k : ℕ) (hk : k≤n) (range : PreparedFixedUniformRange W k),
    (valPMF (shuffleRetainedPermutationReference initial k hk range)).bind
      (fun cache=>PMF.pure cache.asEquiv)=
      (valPMF (fisherYatesDown n k hk)).bind (fun σ=>PMF.pure (σ*initial.asEquiv)) :=by
  intro k
  induction k with
  | zero=>
    intro hk range
    simp only [shuffleRetainedPermutationReference,fisherYatesDown,valPMF_ofComp,Comp.pure_val,PMF.pure_bind,one_mul]
  | succ k ih=>
    intro hk range
    rw [shuffleRetainedPermutationReference,fisherYatesDown]
    simp only [valPMF_seq,valPMF_ofComp,Comp.pure_val,Comp.emit_val,PMF.bind_bind,PMF.pure_bind,
      RetainedPermutation.swap_val]
    rw [preparedFixedUniformFin_valueLaw,valPMF_uniformFinLV]
    congr 1
    funext r
    have ihAny (candidate : PreparedFixedUniformRange W k) :
        (valPMF (shuffleRetainedPermutationReference initial candidate.size
          (by rw [candidate.size_eq];omega) (candidate.size_eq.symm ▸ candidate))).bind
          (fun cache=>PMF.pure cache.asEquiv)=
          (valPMF (fisherYatesDown n k (by omega))).bind (fun σ=>PMF.pure (σ*initial.asEquiv)) :=by
      cases candidate with
      | mk inner mask maskEq fits=>
        cases inner with
        | mk size hs B hB=>
          subst size
          exact ih (by omega) ⟨⟨k,rfl,B,hB⟩,mask,maskEq,fits⟩
    let next:=(decrementPreparedFixedUniformRange range).val
    have invariant:=ihAny next
    have lifted:=congrArg (fun law : PMF (Equiv.Perm (Fin n))=>law.bind
      (fun σ=>PMF.pure (Equiv.swap (⟨k,by omega⟩ : Fin n)
        (⟨r.val,by have :=r.isLt;omega⟩ : Fin n)*σ))) invariant
    simp only [PMF.bind_bind,PMF.pure_bind] at lifted
    have indexEq : (⟨next.size,by rw [next.size_eq];omega⟩ : Fin n)=⟨k,by omega⟩ :=Fin.ext next.size_eq
    change (valPMF (shuffleRetainedPermutationReference initial next.size _ _)).bind
      (fun cache=>PMF.pure (Equiv.swap (⟨next.size,by rw [next.size_eq];omega⟩ : Fin n) _*cache.asEquiv))=_
    rw [indexEq]
    simpa only [Comp.emitN_val,mul_assoc] using lifted

/-- Actual dispatch consumes the charged comparison and branch result.
The reference above is used only for full trace equality and its probability
proof; no reference permutation is executed. -/
noncomputable def shuffleRetainedPermutation {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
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
    LVComp.seq (LVComp.ofComp (Comp.emit .call ())) fun _=>
    LVComp.seq (shuffleRetainedPermutation initial next.size
      (by rw [next.size_eq];omega) (next.size_eq.symm ▸ next)) fun permutation=>
      LVComp.ofComp (permutation.swap ⟨next.size,by rw [next.size_eq];omega⟩
        ⟨r.val,by have:=r.isLt;omega⟩)
termination_by k
decreasing_by rw [next.size_eq];omega

private theorem shuffleRetainedPermutation_eq_reference {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n)
    (range : PreparedFixedUniformRange W k) : shuffleRetainedPermutation initial k hk range=
      shuffleRetainedPermutationReference initial k hk range :=by
  induction k using Nat.strong_induction_on with
  | h k ih=>
    cases k with
    | zero=>
      rw [shuffleRetainedPermutation,shuffleRetainedPermutationReference]
      simp only [LVComp.seq,LVComp.ofComp,PMF.pure_bind,Comp.wordZeroGuard_val,
        Comp.wordZeroGuard_trace,decide_true,↓reduceDIte,Comp.pure]
      unfold LVComp.pmfMap
      rw [PMF.pure_bind]
      rfl
    | succ k=>
      rw [shuffleRetainedPermutation,shuffleRetainedPermutationReference]
      simp only [LVComp.seq,LVComp.ofComp,PMF.pure_bind,Comp.wordZeroGuard_val,
        Comp.wordZeroGuard_trace,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false,
        Bool.false_eq_true,↓reduceDIte,Nat.add_sub_cancel]
      simp_rw [ih (decrementPreparedFixedUniformRange range).val.size
        (by rw [(decrementPreparedFixedUniformRange range).val.size_eq];omega)]

theorem shuffleRetainedPermutation_expectedCost {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n) (range : PreparedFixedUniformRange W k) :
    LVComp.expectedCost (shuffleRetainedPermutation initial k hk range)≤51*(k:ENNReal)+2 :=by
  rw [shuffleRetainedPermutation_eq_reference]
  exact shuffleRetainedPermutationReference_expectedCost initial k hk range

theorem shuffleRetainedPermutation_valueLaw {W capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (initial : RetainedPermutation capacity n live) (k : ℕ) (hk : k≤n) (range : PreparedFixedUniformRange W k) :
    (valPMF (shuffleRetainedPermutation initial k hk range)).bind (fun cache=>PMF.pure cache.asEquiv)=
      (valPMF (fisherYatesDown n k hk)).bind (fun σ=>PMF.pure (σ*initial.asEquiv)) :=by
  rw [shuffleRetainedPermutation_eq_reference]
  exact shuffleRetainedPermutationReference_valueLaw initial k hk range

/-- The actual two-column reservation provides enough strict margin for
its rejection range power, including n=0. This derives the RNG width proof
from the caller's global address-width certificate. -/
theorem permutationRange_fits_of_capacity {W capacity : ℕ} (before : ScalarArena capacity)
    (n : ℕ) (space : before.cursor+6+2*n≤capacity) (addressFits : capacity<2^W) :
    2^Nat.clog 2 n<2^W :=by
  have range:=wordClog_power_bound n
  omega

/-- A complete permutation in the caller's two fresh owned columns. The
initializer and range are deterministic computations; their actual returned
values are the loop inputs and their traces precede the loop. The live-span
index is erased and denotes exactly those returned allocations. -/
noncomputable def uniformRetainedPermutation {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity)
    (wordFits : 2^Nat.clog 2 n<2^W) :
    let initialized:=buildRetainedIdentityPermutation before live bounded disjoint n space
    LVComp (RetainedPermutation capacity n
      (initialized.val.second.table.span::initialized.val.first.table.span::live)) :=
  let initialized:=buildRetainedIdentityPermutation before live bounded disjoint n space
  let range:=buildPreparedFixedUniformRange W n wordFits
  LVComp.seq (LVComp.ofComp (⟨(),initialized.trace++range.trace⟩ : Comp Unit)) fun _=>
    shuffleRetainedPermutation initialized.val.cache n (le_refl n) range.val

theorem uniformRetainedPermutation_expectedCost {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity)
    (wordFits : 2^Nat.clog 2 n<2^W) :
    LVComp.expectedCost (uniformRetainedPermutation before live bounded disjoint n space wordFits)≤128*(n+1:ENNReal) :=by
  have initialCost:=buildRetainedIdentityPermutation_cost before live bounded disjoint n space
  have range:=buildPreparedFixedUniformRange_cost W n wordFits
  have logBound : Nat.clog 2 n≤n :=Nat.clog_le_of_le_pow
    (le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
  have setup : (buildRetainedIdentityPermutation before live bounded disjoint n space).cost+
      (buildPreparedFixedUniformRange W n wordFits).cost≤26*n+45 :=by omega
  unfold uniformRetainedPermutation
  have run:=shuffleRetainedPermutation_expectedCost
    (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache n (le_refl n)
    (buildPreparedFixedUniformRange W n wordFits).val
  apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) (26*(n:ENNReal)+45) (51*(n:ENNReal)+2)
    (LVComp.ofComp_alwaysCorrect _ _ trivial) ?_ (fun _ _=>run)) ?_
  · rw [LVComp.ofComp_expectedCost]
    change (((buildRetainedIdentityPermutation before live bounded disjoint n space).trace++
      (buildPreparedFixedUniformRange W n wordFits).trace).length:ENNReal)≤_
    rw [List.length_append]
    exact_mod_cast setup
  · push_cast
    calc 26*(n:ENNReal)+45+(51*(n:ENNReal)+2)=77*(n:ENNReal)+47 :=by ring
         _≤128*(n:ENNReal)+128 :=by gcongr <;>norm_num
         _=128*((n:ENNReal)+1) :=by ring

theorem uniformRetainedPermutation_valueLaw {W capacity : ℕ} (before : ScalarArena capacity)
    (live : List (ScalarSpan capacity)) (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint) (n : ℕ)
    (space : before.cursor+6+2*n≤capacity)
    (wordFits : 2^Nat.clog 2 n<2^W) :
    (valPMF (uniformRetainedPermutation before live bounded disjoint n space wordFits)).bind
      (fun cache=>PMF.pure cache.asEquiv)=uniformPermPMF n :=by
  unfold uniformRetainedPermutation
  rw [valPMF_seq,valPMF_ofComp,PMF.pure_bind]
  have law:=shuffleRetainedPermutation_valueLaw
    (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache n (le_refl n)
    (buildPreparedFixedUniformRange W n wordFits).val
  have identity : (buildRetainedIdentityPermutation before live bounded disjoint n space).val.cache.asEquiv=1 :=
    buildRetainedIdentityPermutation_val before live bounded disjoint n space
  simp only [identity,mul_one,PMF.bind_pure] at law
  exact law.trans (valPMF_uniformPerm n)

end SSSP.Routing
