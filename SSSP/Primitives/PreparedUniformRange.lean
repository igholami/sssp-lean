import SSSP.Primitives.WordClog
import SSSP.Routing.SamplePrimitives

/-! Rejection draws consume retained word range bounds. The initial logarithm
and power are computed once; decreasing ranges update the power by one shift. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- Inline two-register ABI; the erased equalities are not stored fields. -/
structure PreparedUniformRange (h : ℕ) where
  size : ℕ
  size_eq : size=h
  B : ℕ
  B_eq : B=2^Nat.clog 2 h

noncomputable def buildPreparedUniformRange (h : ℕ) : Comp (PreparedUniformRange h) :=by
  let size:=Comp.emit .wordAdd (h+0)
  let exponent:=wordClog size.val
  let power:=Comp.emit .wordShift ((1:ℕ) <<< exponent.val)
  have hp : power.val=2^Nat.clog 2 h :=by
    change (1:ℕ) <<< (wordClog h).val=_
    rw [Nat.shiftLeft_eq,Nat.one_mul,wordClog_correct]
  exact ⟨⟨size.val,rfl,power.val,hp⟩,
    size.trace++exponent.trace++power.trace⟩

theorem buildPreparedUniformRange_cost (h : ℕ) :
    (buildPreparedUniformRange h).cost≤8*Nat.clog 2 h+6 :=by
  have hc:=wordClog_cost h
  unfold buildPreparedUniformRange
  simp only [Comp.cost,List.length_append]
  change 1+(wordClog h).cost+1≤_
  omega

private theorem clog_le_self (h : ℕ) : Nat.clog 2 h≤h :=by
  apply Nat.clog_le_of_le_pow
  exact le_of_lt (Nat.lt_pow_self (by decide : 1<2))

theorem buildPreparedUniformRange_cost_linear (h : ℕ) (hh : 0<h) :
    (buildPreparedUniformRange h).cost≤16*h :=by
  have hc:=buildPreparedUniformRange_cost h
  have hl:=clog_le_self h
  omega

private theorem range_power_pred (h : ℕ) :
    (if 1<2^Nat.clog 2 (h+1) ∧ h≤2^Nat.clog 2 (h+1)/2 then
      2^Nat.clog 2 (h+1)/2 else 2^Nat.clog 2 (h+1))=2^Nat.clog 2 h :=by
  by_cases hz : h=0
  · subst h
    simp
  · have hp : 0<h :=Nat.pos_of_ne_zero hz
    let k:=Nat.clog 2 (h+1)
    have hk : 0<k :=Nat.clog_pos (by decide) (by omega)
    have half : 2^k/2=2^(k-1) :=by
      have hpow : 2^k=2^(k-1)*2 :=by
        rw [←pow_succ]
        congr 1
        omega
      rw [hpow]
      omega
    have hlo : 2^(k-1)≤h :=by
      have hh : 2^(k-1)<h+1 :=(Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : k-1<Nat.clog 2 (h+1))
      omega
    have hB : 1<2^k :=by
      have hh : 2^1≤2^k :=Nat.pow_le_pow_right (by decide) hk
      norm_num at hh ⊢
      omega
    change (if 1<2^k ∧ h≤2^k/2 then 2^k/2 else 2^k)=_
    rw [half]
    by_cases hc : h≤2^(k-1)
    · have he : h=2^(k-1) :=by omega
      simp only [hB,hc,and_self,ite_true]
      rw [he,Nat.clog_pow 2 (k-1) (by decide)]
    · have hm : Nat.clog 2 h=k :=by
        apply Nat.le_antisymm
        · exact Nat.clog_mono_right 2 (by omega)
        · have hh : k-1<Nat.clog 2 h :=(Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
          omega
      simp only [hB,hc,and_false,ite_false,hm]

/-- Six word/control operations update a two-register range bundle. -/
noncomputable def decrementPreparedUniformRange {h : ℕ} (range : PreparedUniformRange (h+1)) :
    Comp (PreparedUniformRange h) :=by
  let size:=Comp.emit .wordSub (range.size-1)
  let half:=Comp.emit .wordShift (range.B/2)
  let large:=Comp.emit .wordCmp (decide (1<range.B))
  let inside:=Comp.emit .wordCmp (decide (size.val≤half.val))
  let both:=Comp.emit .wordBit (large.val && inside.val)
  let branch:=Comp.emit .branch both.val
  let power:=if branch.val then half.val else range.B
  have hs : size.val=h :=by simp only [size,Comp.emit_val,range.size_eq];omega
  have hb : power=2^Nat.clog 2 h :=by
    simpa only [power,branch,both,large,inside,half,Comp.emit_val,
      hs,range.B_eq,Bool.and_eq_true,decide_eq_true_eq] using range_power_pred h
  exact ⟨⟨size.val,hs,power,hb⟩,size.trace++half.trace++large.trace++inside.trace++both.trace++branch.trace⟩

theorem decrementPreparedUniformRange_cost {h : ℕ} (range : PreparedUniformRange (h+1)) :
    (decrementPreparedUniformRange range).cost=6 :=rfl

/-- The rejection-range power, including its overshoot, fits a polynomial word
bound whenever h does. This does not assert a width bound for arbitrary Nats. -/
theorem PreparedUniformRange.power_bound {h : ℕ} (range : PreparedUniformRange h) :
    range.B≤2*(h+1) :=by rw [range.B_eq];exact wordClog_power_bound h

noncomputable def preparedUniformTrialLV {h : ℕ} (range : PreparedUniformRange h) (hh : 0<h) :
    LVComp (Option (Fin h)) :=
  LVComp.pmfMap (fun r : Fin range.B=>
    if hr : r.val<range.size then
      (⟨some ⟨r.val,lt_of_lt_of_eq hr range.size_eq⟩,[.randWord,.wordCmp,.branch]⟩ : Comp (Option (Fin h)))
    else ⟨none,[.randWord,.wordCmp,.branch]⟩)
    (LVComp.uniformFinPMF range.B (by rw [range.B_eq];positivity))

theorem preparedUniformTrialLV_eq {h : ℕ} (range : PreparedUniformRange h) (hh : 0<h) :
    preparedUniformTrialLV range hh=SSSP.Routing.uniformTrialLV h hh :=by
  rcases range with ⟨size,hs,B,hB⟩
  subst size
  subst B
  rfl

/-- The bundle is two retained scalar registers, not a heap object. Capturing
those registers aliases existing values; an array of such bundles must use
separate scalar columns and charge its own stores/loads. -/
noncomputable def preparedUniformFinLV {h : ℕ} (range : PreparedUniformRange h) (hh : 0<h) :
    LVComp (Fin h) :=
  LVComp.countedRepeatUntil (preparedUniformTrialLV range hh) (by
    rw [preparedUniformTrialLV_eq]
    exact lt_of_lt_of_le (by norm_num) (SSSP.Routing.uniformTrialLV_successProb_bound h hh))

theorem preparedUniformFinLV_eq {h : ℕ} (range : PreparedUniformRange h) (hh : 0<h) :
    preparedUniformFinLV range hh=SSSP.Routing.uniformFinLV h hh :=by
  rcases range with ⟨size,hs,B,hB⟩
  subst size
  subst B
  rfl

theorem preparedUniformFinLV_expectedCost_le {h : ℕ} (range : PreparedUniformRange h) (hh : 0<h) :
    LVComp.expectedCost (preparedUniformFinLV range hh)≤14 :=by
  rw [preparedUniformFinLV_eq]
  exact SSSP.Routing.uniformFinLV_expectedCost_le h hh

end SSSP.Primitives
