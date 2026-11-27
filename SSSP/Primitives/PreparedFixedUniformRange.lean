import SSSP.Primitives.PreparedUniformRange
import SSSP.Primitives.UniformWordMask

/-! Fixed-width rejection sampling. The prepared inline ABI has three word
registers (size, range power, mask). W is the machine word width, not a runtime
logarithm. Strict range-power fit is required: storing B=2^W is forbidden.
The only random source in a trial is one uniform W-bit word. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Routing
open scoped Classical

structure PreparedFixedUniformRange (W h : ℕ) where
  range : PreparedUniformRange h
  mask : ℕ
  mask_eq : mask=range.B-1
  power_fits : range.B<2^W

/-- Returned counter word alias used by loops. -/
def PreparedFixedUniformRange.size {W h : ℕ} (range : PreparedFixedUniformRange W h) : ℕ :=range.range.size
@[simp] theorem PreparedFixedUniformRange.size_eq {W h : ℕ} (range : PreparedFixedUniformRange W h) :
    range.size=h :=range.range.size_eq

/-- Add the one computed mask register to an already computed range. -/
def prepareFixedUniformRange {W h : ℕ} (range : PreparedUniformRange h)
    (fits : range.B<2^W) : Comp (PreparedFixedUniformRange W h) :=
  let mask:=Comp.emit .wordSub (range.B-1)
  ⟨⟨range,mask.val,rfl,fits⟩,mask.trace⟩

@[simp] theorem prepareFixedUniformRange_cost {W h : ℕ} (range : PreparedUniformRange h)
    (fits : range.B<2^W) : (prepareFixedUniformRange range fits).cost=1 :=rfl

noncomputable def buildPreparedFixedUniformRange (W h : ℕ) (fits : 2^Nat.clog 2 h<2^W) :
    Comp (PreparedFixedUniformRange W h) :=
  let range:=buildPreparedUniformRange h
  let masked:=prepareFixedUniformRange range.val (by rw [range.val.B_eq];exact fits)
  ⟨masked.val,range.trace++masked.trace⟩

theorem buildPreparedFixedUniformRange_cost (W h : ℕ) (fits : 2^Nat.clog 2 h<2^W) :
    (buildPreparedFixedUniformRange W h fits).cost≤8*Nat.clog 2 h+7 :=by
  have range:=buildPreparedUniformRange_cost h
  unfold buildPreparedFixedUniformRange
  simp only [Comp.cost,List.length_append,prepareFixedUniformRange,Comp.emit,List.length_singleton] at *
  omega

theorem PreparedFixedUniformRange.bits_lt {W h : ℕ} (range : PreparedFixedUniformRange W h) :
    Nat.clog 2 h<W :=by
  have fits:=range.power_fits
  rw [range.range.B_eq] at fits
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp fits

theorem PreparedFixedUniformRange.registers_fit {W h : ℕ} (range : PreparedFixedUniformRange W h) :
    range.range.size<2^W ∧range.range.B<2^W ∧range.mask<2^W :=by
  have size:=Nat.le_pow_clog (by decide : 1<2) h
  have sizeB : range.range.size≤range.range.B :=by
    calc _ =h:=range.range.size_eq
         _ ≤2^Nat.clog 2 h:=size
         _ =range.range.B:=range.range.B_eq.symm
  have mask:=range.mask_eq
  have fits:=range.power_fits
  omega

private def compareMaskedUniformWord {W h : ℕ} (range : PreparedFixedUniformRange W h)
    (low : Fin (2^Nat.clog 2 h)) : Comp (Option (Fin h)) :=
  let compared:=Comp.emit .wordCmp (decide (low.val<range.range.size))
  let selected:=Comp.emit .branch compared.val
  let output:=if success : selected.val=true then
      some (⟨low.val,lt_of_lt_of_eq (of_decide_eq_true success) range.range.size_eq⟩ : Fin h)
    else none
  ⟨output,compared.trace++selected.trace⟩

@[simp] private theorem compareMaskedUniformWord_cost {W h : ℕ} (range : PreparedFixedUniformRange W h)
    (low : Fin (2^Nat.clog 2 h)) : (compareMaskedUniformWord range low).cost=2 :=rfl

noncomputable def preparedFixedUniformTrial {W h : ℕ} (range : PreparedFixedUniformRange W h) :
    LVComp (Option (Fin h)) :=
  LVComp.seq (uniformMaskedWord W (Nat.clog 2 h) range.mask
    (Nat.le_of_lt range.bits_lt) (by rw [range.mask_eq,range.range.B_eq])) fun low=>
      LVComp.ofComp (compareMaskedUniformWord range low)

theorem preparedFixedUniformTrial_valueLaw {W h : ℕ} (range : PreparedFixedUniformRange W h) (hh : 0<h) :
    valPMF (preparedFixedUniformTrial range)=valPMF (uniformTrialLV h hh) :=by
  unfold preparedFixedUniformTrial
  rw [valPMF_seq]
  change ((uniformMaskedWord W (Nat.clog 2 h) range.mask _ _).bind (fun run=>PMF.pure run.val)).bind _=_
  rw [uniformMaskedWord_valueLaw]
  unfold uniformTrialLV valPMF LVComp.pmfMap
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind,compareMaskedUniformWord,Comp.emit_val,range.range.size_eq,
    LVComp.ofComp,PMF.pure_bind,decide_eq_true_eq]
  congr 1
  funext low
  by_cases succeeds : low.val<h <;>simp [succeeds]

theorem preparedFixedUniformTrial_expectedCost {W h : ℕ} (range : PreparedFixedUniformRange W h) :
    LVComp.expectedCost (preparedFixedUniformTrial range)≤4 :=by
  unfold preparedFixedUniformTrial
  apply le_trans (LVComp.seq_expectedCost_le _ _ (fun _=>True) 2 2
    (fun _ _=>trivial) (le_of_eq (uniformMaskedWord_expectedCost _ _ _ _ _)) ?_) (by norm_num)
  intro low _
  simp only [LVComp.ofComp_expectedCost,compareMaskedUniformWord_cost, Nat.cast_ofNat,le_refl]

private theorem successProb_valueLaw {α : Type} (trial : LVComp (Option α)) :
    LVComp.successProb trial=∑'a : Option α,valPMF trial a*(if a.isSome then 1 else 0) :=by
  rw [←tsum_valPMF_mul]
  unfold LVComp.successProb
  congr 1
  funext c
  split_ifs <;>simp

theorem preparedFixedUniformTrial_success {W h : ℕ} (range : PreparedFixedUniformRange W h) (hh : 0<h) :
    LVComp.successProb (preparedFixedUniformTrial range)=LVComp.successProb (uniformTrialLV h hh) :=by
  rw [successProb_valueLaw,successProb_valueLaw,preparedFixedUniformTrial_valueLaw range hh]

noncomputable def preparedFixedUniformFin {W h : ℕ} (range : PreparedFixedUniformRange W h) (hh : 0<h) :
    LVComp (Fin h) :=
  LVComp.countedRepeatUntil (preparedFixedUniformTrial range) (by
    rw [preparedFixedUniformTrial_success range hh]
    exact lt_of_lt_of_le (by norm_num) (uniformTrialLV_successProb_bound h hh))

theorem preparedFixedUniformFin_expectedCost {W h : ℕ} (range : PreparedFixedUniformRange W h) (hh : 0<h) :
    LVComp.expectedCost (preparedFixedUniformFin range hh)≤14 :=by
  have attempt:=preparedFixedUniformTrial_expectedCost range
  have success : (1:ENNReal)/2≤LVComp.successProb (preparedFixedUniformTrial range) :=by
    rw [preparedFixedUniformTrial_success range hh]
    exact uniformTrialLV_successProb_bound h hh
  have runtime:=LVComp.countedRepeatUntil_expectedCost_le (preparedFixedUniformTrial range)
    (lt_of_lt_of_le (by norm_num) success)
  unfold preparedFixedUniformFin
  apply runtime.trans
  calc _ ≤(4+3)/((1:ENNReal)/2) :=ENNReal.div_le_div (by gcongr) success
       _ =14 :=by rw [div_eq_mul_inv,one_div,inv_inv];norm_num

theorem preparedFixedUniformFin_valueLaw {W h : ℕ} (range : PreparedFixedUniformRange W h) (hh : 0<h) :
    valPMF (preparedFixedUniformFin range hh)=LVComp.uniformFinPMF h hh :=by
  have bridge : valPMF (preparedFixedUniformFin range hh)=valPMF (uniformFinLV h hh) :=by
    unfold preparedFixedUniformFin uniformFinLV
    rw [valPMF_countedRepeatUntil_eq_repeatUntil,valPMF_countedRepeatUntil_eq_repeatUntil,
      valPMF_repeatUntil,valPMF_repeatUntil]
    ext a
    rw [valPMF_condSuccess_apply,valPMF_condSuccess_apply,
      preparedFixedUniformTrial_valueLaw range hh,preparedFixedUniformTrial_success range hh]
  exact bridge.trans (valPMF_uniformFinLV h hh)

/-- The decremented cached power and mask are produced once per next range. -/
noncomputable def decrementPreparedFixedUniformRange {W h : ℕ}
    (range : PreparedFixedUniformRange W (h+1)) : Comp (PreparedFixedUniformRange W h) :=
  let next:=decrementPreparedUniformRange range.range
  let mask:=Comp.emit .wordSub (next.val.B-1)
  have fits : next.val.B<2^W :=by
    have monotone : next.val.B≤range.range.B :=by
      rw [next.val.B_eq,range.range.B_eq]
      exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.clog_mono_right 2 (by omega : h≤h+1))
    exact lt_of_le_of_lt monotone range.power_fits
  ⟨⟨next.val,mask.val,rfl,fits⟩,next.trace++mask.trace⟩

@[simp] theorem decrementPreparedFixedUniformRange_cost {W h : ℕ}
    (range : PreparedFixedUniformRange W (h+1)) :
    (decrementPreparedFixedUniformRange range).cost=7 :=by
  unfold decrementPreparedFixedUniformRange
  change (decrementPreparedUniformRange range.range).cost+1=7
  rw [decrementPreparedUniformRange_cost]


end SSSP.Primitives
