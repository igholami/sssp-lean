import SSSP.Model.CostModel
import SSSP.Model.CertifiedBind
import SSSP.Model.ControlPrimitives
import Mathlib.Data.Nat.Log
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/- The two fuel cases spell out the same zero-counter test and dispatch.
The entry wrapper below is an inline block; recursive loop transitions are
algorithm calls and carry their own call operation. -/
noncomputable def wordClogLoop (x fuel k p : ℕ) : Comp ℕ :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure k else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    Comp.bind (Comp.emit .wordCmp (decide (p<x))) fun compared=>
    Comp.bind (Comp.emit .branch compared) fun grow=>
    if grow then
      Comp.bind (Comp.emit .wordAdd (p+p)) fun next=>
      Comp.bind (Comp.emit .wordAdd (k+1)) fun index=>
      (Comp.emit .wordSub (fuel-1)).bindCertified fun remaining equality=>
      Comp.bind (Comp.emit .call ()) fun _=>wordClogLoop x remaining index next
    else Comp.pure k
termination_by fuel
decreasing_by
  simp only [Comp.emit_val] at equality
  omega

theorem wordClogLoop_correct (x fuel k : ℕ) (hk : k≤Nat.clog 2 x)
    (hf : Nat.clog 2 x≤k+fuel) :
    (wordClogLoop x fuel k (2^k)).val=Nat.clog 2 x :=by
  induction fuel generalizing k with
  | zero=>
    have he : k=Nat.clog 2 x :=by omega
    rw [wordClogLoop]
    simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using he
  | succ fuel ih=>
    have guardFalse : (Comp.wordZeroGuard (fuel+1)).val.val=false :=by
      rw [Comp.wordZeroGuard_val];simp
    rw [wordClogLoop]
    by_cases small : k<Nat.clog 2 x
    · have hp : 2^k<x :=(Nat.lt_clog_iff_pow_lt (by decide)).mp small
      simp only [Comp.bind_val',guardFalse,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,
        hp,decide_true,↓reduceIte,Comp.bindCertified_val,Nat.add_sub_cancel]
      have power : 2^k+2^k=2^(k+1) :=by rw [pow_succ];omega
      rw [power]
      exact ih (k+1) (by omega) (by omega)
    · have he : k=Nat.clog 2 x :=by omega
      have hp : ¬2^k<x :=by
        have bound:=Nat.le_pow_clog (by decide : 1<2) x
        rw [←he] at bound
        omega
      simp only [Comp.bind_val',guardFalse,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,
        hp,decide_false,↓reduceIte,Comp.pure_val]
      exact he

theorem wordClogLoop_cost (x fuel k : ℕ) (hk : k≤Nat.clog 2 x)
    (hf : Nat.clog 2 x≤k+fuel) :
    (wordClogLoop x fuel k (2^k)).cost≤8*(Nat.clog 2 x-k)+4 :=by
  induction fuel generalizing k with
  | zero=>
    rw [wordClogLoop]
    simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_cost]
    omega
  | succ fuel ih=>
    have guardFalse : (Comp.wordZeroGuard (fuel+1)).val.val=false :=by
      rw [Comp.wordZeroGuard_val];simp
    rw [wordClogLoop]
    by_cases small : k<Nat.clog 2 x
    · have hp : 2^k<x :=(Nat.lt_clog_iff_pow_lt (by decide)).mp small
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,guardFalse,Bool.false_eq_true,
        ↓reduceDIte,Comp.emit_cost,Comp.emit_val,hp,decide_true,↓reduceIte,
        Comp.bindCertified_cost,Comp.bindCertified_val,Nat.add_sub_cancel]
      have power : 2^k+2^k=2^(k+1) :=by rw [pow_succ];omega
      rw [power]
      have rest:=ih (k+1) (by omega) (by omega)
      simp only [Comp.bindCertified,Comp.cost,Comp.bind,Comp.emit,List.length_append,
        List.length_cons,List.length_nil,Nat.add_sub_cancel] at rest ⊢
      omega
    · have he : k=Nat.clog 2 x :=by omega
      have hp : ¬2^k<x :=by
        have bound:=Nat.le_pow_clog (by decide : 1<2) x
        rw [←he] at bound
        omega
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,guardFalse,Bool.false_eq_true,
        ↓reduceDIte,Comp.emit_cost,Comp.emit_val,hp,decide_false,↓reduceIte,Comp.pure_cost]
      omega

noncomputable def wordClog (x : ℕ) : Comp ℕ := wordClogLoop x x 0 1

theorem wordClog_correct (x : ℕ) : (wordClog x).val = Nat.clog 2 x := by
 apply wordClogLoop_correct x x 0 (Nat.zero_le _)
 have h : x ≤ 2^x := le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
 simpa only [Nat.zero_add] using Nat.clog_le_of_le_pow h

theorem wordClog_cost (x : ℕ) : (wordClog x).cost ≤ 8 * Nat.clog 2 x + 4 := by
 have h : x ≤ 2^x := le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))
 simpa only [Nat.sub_zero,pow_zero,wordClog] using wordClogLoop_cost x x 0 (Nat.zero_le _) (by simpa only [Nat.zero_add] using Nat.clog_le_of_le_pow h)

/-- The overshooting power in the logarithm loop is polynomially bounded,
including the x=0 and x=1 cases. This is a word-size fact, not a cost premise. -/
theorem wordClog_power_bound (x : ℕ) : 2^Nat.clog 2 x ≤ 2*(x+1) := by
  by_cases hzero : Nat.clog 2 x=0
  · simp only [hzero,pow_zero]
    omega
  · have hp : 0<Nat.clog 2 x :=Nat.pos_of_ne_zero hzero
    have hs : Nat.clog 2 x=(Nat.clog 2 x-1)+1 :=by omega
    have hpred : 2^(Nat.clog 2 x-1)<x :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    calc 2^Nat.clog 2 x=2^(Nat.clog 2 x-1)*2 :=by conv_lhs => rw [hs,pow_succ]
         _ ≤ 2*(x+1) :=by omega

/-- Both word counters in a correctly initialized loop stay polynomial in x. -/
theorem wordClog_counter_bound (x k : ℕ) (hk : k≤Nat.clog 2 x) :
    k≤x ∧ 2^k≤2*(x+1) := by
  have hself : Nat.clog 2 x≤x :=Nat.clog_le_of_le_pow
    (le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
  exact ⟨hk.trans hself,(Nat.pow_le_pow_right (by decide) hk).trans (wordClog_power_bound x)⟩

/-- Reachable register triples of the actual logarithm loop. The grow rule is
exactly its positive-fuel/positive-comparison branch; the remaining counter
and next power are the returned subtraction/addition results. -/
inductive WordClogReach (x : ℕ) : ℕ→ℕ→ℕ→Prop
  | start : WordClogReach x x 0 1
  | grow {fuel k p : ℕ} : WordClogReach x (fuel+1) k p→p<x→
      WordClogReach x fuel (k+1) (p+p)

theorem WordClogReach.counter_budget {x fuel k p : ℕ} (reached : WordClogReach x fuel k p) :
    fuel+k=x :=by
  induction reached with
  | start=>omega
  | grow reached test ih=>omega

theorem WordClogReach.register_bounds {x fuel k p : ℕ} (reached : WordClogReach x fuel k p) :
    fuel≤x ∧k≤x ∧p≤2*(x+1) :=by
  have counters:=reached.counter_budget
  have power : p≤2*(x+1) :=by
    induction reached with
    | start=>omega
    | grow reached test ih=>omega
  exact ⟨by omega,by omega,power⟩

/-- Includes the prospective grow-branch arithmetic intermediates. A caller
that proves this polynomial bound below 2^W obtains fixed-width operations,
not merely a bound on the final logarithm. -/
theorem WordClogReach.grow_bounds {x fuel k p : ℕ} (reached : WordClogReach x fuel k p)
    (positive : 0<fuel) (test : p<x) :
    fuel-1≤2*(x+1) ∧k+1≤2*(x+1) ∧p+p≤2*(x+1) :=by
  have budget:=reached.counter_budget
  omega

theorem WordClogReach.fits {x fuel k p W : ℕ} (reached : WordClogReach x fuel k p)
    (width : 2*(x+1)<2^W) : fuel<2^W ∧k<2^W ∧p<2^W :=by
  have bounds:=reached.register_bounds
  omega

end SSSP.Primitives
