import SSSP.Model.CountedRejection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! A fixed-width random word followed by an actual low-bit mask. Uniformity
of the masked word is a theorem about the one fixed-width primitive, not an
additional arbitrary-range randomness primitive. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

private theorem product_mod_uniform (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    LVComp.pmfMap (fun r : Fin (m*n)=>r.modNat)
      (LVComp.uniformFinPMF (m*n) (Nat.mul_pos hm hn))=LVComp.uniformFinPMF n hn :=by
  classical
  ext j
  rw [LVComp.pmfMap_apply,LVComp.uniformFinPMF_apply]
  simp only [LVComp.uniformFinPMF_apply]
  let bijection : Fin m×Fin n≃Fin (m*n):=finProdFinEquiv
  let mass : Fin (m*n)→ENNReal:=fun r=>
    @ite ENNReal (j=r.modNat) (Classical.propDecidable _) ((m*n : ℕ):ENNReal)⁻¹ 0
  have reindex : (∑'r : Fin (m*n),mass r)=∑'pair : Fin m×Fin n,mass (bijection pair) :=
    (bijection.tsum_eq mass).symm
  change (∑'r : Fin (m*n),mass r)=_
  rw [reindex]
  dsimp only [mass]
  have low (pair : Fin m×Fin n) : (bijection pair).modNat=pair.2 :=by
    exact congrArg Prod.snd (bijection.left_inv pair)
  simp_rw [low]
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Nat.ne_of_gt hm))
    (Or.inl (ENNReal.natCast_ne_top m))]
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hm) (ENNReal.natCast_ne_top m),one_mul]

/-- Draw exactly one W-bit word and mask to k low bits. The bound is an
instruction-width certificate; callers storing the range power need the
stronger k<W so that 2^k itself fits in a word. -/
noncomputable def uniformMaskedWord (W k mask : ℕ) (_fits : k≤W)
    (mask_eq : mask=2^k-1) : LVComp (Fin (2^k)) :=
  LVComp.pmfMap (fun raw : Fin (2^W)=>
    let low:=Comp.emit .wordBit (raw.val &&& mask)
    have bound : low.val<2^k :=by
      change raw.val &&& mask<2^k
      rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    (⟨⟨low.val,bound⟩,[.randWord]++low.trace⟩ : Comp (Fin (2^k))))
    (LVComp.uniformFinPMF (2^W) (by positivity))

/-- Mathematical low-bit pushforward of a uniform full word. -/
theorem uniform_word_lowBits (W k : ℕ) (fits : k≤W) :
    LVComp.pmfMap (fun raw : Fin (2^W)=>
      (⟨raw.val % 2^k,Nat.mod_lt _ (by positivity)⟩ : Fin (2^k)))
      (LVComp.uniformFinPMF (2^W) (by positivity))=
      LVComp.uniformFinPMF (2^k) (by positivity) :=by
  have power : 2^W=2^(W-k)*2^k :=by rw [←pow_add,Nat.sub_add_cancel fits]
  have law:=product_mod_uniform (2^(W-k)) (2^k) (by positivity) (by positivity)
  have generic (whole : ℕ) (positive : 0<whole)
      (equal : whole=2^(W-k)*2^k) :
      LVComp.pmfMap (fun raw : Fin whole=>
        (⟨raw.val % 2^k,Nat.mod_lt _ (by positivity)⟩ : Fin (2^k)))
        (LVComp.uniformFinPMF whole positive)=LVComp.uniformFinPMF (2^k) (by positivity) :=by
    subst whole
    exact law
  exact generic (2^W) (by positivity) power

/-- The two executed instructions leave exactly the uniform low-bit value law. -/
theorem uniformMaskedWord_valueLaw (W k mask : ℕ) (fits : k≤W) (mask_eq : mask=2^k-1) :
    (uniformMaskedWord W k mask fits mask_eq).bind (fun run=>PMF.pure run.val)=
      LVComp.uniformFinPMF (2^k) (by positivity) :=by
  unfold uniformMaskedWord LVComp.pmfMap
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind,Comp.emit_val]
  simp only [mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact uniform_word_lowBits W k fits

theorem uniformMaskedWord_expectedCost (W k mask : ℕ) (fits : k≤W) (mask_eq : mask=2^k-1) :
    LVComp.expectedCost (uniformMaskedWord W k mask fits mask_eq)=2 :=by
  unfold LVComp.expectedCost uniformMaskedWord
  rw [LVComp.tsum_pmfMap_mul]
  simp only [Comp.cost,Comp.emit,List.length_append,List.length_singleton]
  rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  norm_num

end SSSP.Primitives
