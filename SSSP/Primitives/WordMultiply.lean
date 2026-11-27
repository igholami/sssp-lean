import SSSP.Primitives.WordClog
import SSSP.Model.CertifiedBind
import Mathlib.Tactic

/-! Counted binary multiplication of word parameters by shifts and additions.
The loop length is returned by the implemented integer-log routine. -/
/- Scalar entry wrappers and primitive compositions are inline blocks. A
recursive transition is an algorithm invocation and has an explicit call
operation; bind/map/proof transport are accounting composition, not additional
runtime subroutine invocations. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def wordMultiplyBits (fuel a b acc : ℕ) : Comp ℕ :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure acc else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    Comp.bind (Comp.emit .wordBit (b%2)) fun bit=>
    Comp.bind (Comp.emit .wordCmp (decide (bit=1))) fun compared=>
    Comp.bind (Comp.emit .branch compared) fun odd=>
    Comp.bind (if odd then Comp.emit .wordAdd (acc+a) else Comp.pure acc) fun next=>
    Comp.bind (Comp.emit .wordShift (a<<<1)) fun doubled=>
    Comp.bind (Comp.emit .wordShift (b>>>1)) fun halved=>
    (Comp.emit .wordSub (fuel-1)).bindCertified fun remaining equality=>
    Comp.bind (Comp.emit .call ()) fun _=>wordMultiplyBits remaining doubled halved next
termination_by fuel
decreasing_by
  simp only [Comp.emit_val] at equality
  omega

theorem wordMultiplyBits_val (fuel a b acc : ℕ) (hb : b < 2 ^ fuel) :
    (wordMultiplyBits fuel a b acc).val = acc + a * b := by
  induction fuel generalizing a b acc with
  | zero =>
    have hz : b = 0 := by simpa using hb
    rw [wordMultiplyBits]
    simp [Comp.bind_val',Comp.wordZeroGuard_val,hz]
  | succ fuel ih =>
    have hhalf : b / 2 < 2 ^ fuel := by
      rw [pow_succ] at hb
      omega
    have hbit : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hdecomp := Nat.mod_add_div b 2
    rw [wordMultiplyBits]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [Comp.bind, Comp.emit, Comp.emitN, Comp.bindCertified, Comp.pure]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_one,Nat.add_sub_cancel]
    rcases hbit with hz | ho
    · simp only [hz, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte,
        Comp.pure_val]
      rw [ih (a * 2) (b / 2) acc hhalf]
      have hs := congrArg (fun x : ℕ => a * x) hdecomp
      rw [hz] at hs
      nlinarith
    · simp only [ho, decide_true, ↓reduceIte, Comp.emit_val]
      rw [ih (a * 2) (b / 2) (acc + a) hhalf]
      have hs := congrArg (fun x : ℕ => a * x) hdecomp
      rw [ho] at hs
      nlinarith

theorem wordMultiplyBits_cost (fuel a b acc : ℕ) :
    (wordMultiplyBits fuel a b acc).cost ≤ 10 * fuel + 2 := by
  induction fuel generalizing a b acc with
  | zero => rw [wordMultiplyBits];simp [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val]
  | succ fuel ih =>
    rw [wordMultiplyBits]
    simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [Comp.bind, Comp.emit, Comp.emitN, Comp.bindCertified, Comp.pure, Comp.cost]
    simp only [Nat.add_sub_cancel]
    by_cases odd : b%2=1
    · simp only [odd,decide_true,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
      have hi := ih (a <<< 1) (b >>> 1) (acc + a)
      dsimp only [Comp.cost] at hi
      omega
    · simp only [odd,decide_false,Bool.false_eq_true,↓reduceIte,List.length_append,List.length_cons,List.length_nil]
      have hi := ih (a <<< 1) (b >>> 1) acc
      dsimp only [Comp.cost] at hi
      omega

noncomputable def wordMultiply (a b : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordAdd (b + 1)) fun limit =>
  Comp.bind (wordClog limit) fun bits => wordMultiplyBits bits a b 0

theorem wordMultiply_val (a b : ℕ) : (wordMultiply a b).val = a * b := by
  simp only [wordMultiply, Comp.bind_val', Comp.emit_val, wordClog_correct]
  have hb : b < 2 ^ Nat.clog 2 (b + 1) := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
    omega
  simpa using wordMultiplyBits_val (Nat.clog 2 (b + 1)) a b 0 hb

theorem wordMultiply_cost (a b : ℕ) :
    (wordMultiply a b).cost ≤ 18 * Nat.clog 2 (b + 1) + 7 := by
  simp only [wordMultiply, Comp.bind_cost', Comp.bind_val', Comp.emit_cost,
    Comp.emit_val, wordClog_correct]
  have hl := wordClog_cost (b + 1)
  have hm := wordMultiplyBits_cost (Nat.clog 2 (b + 1)) a b 0
  omega

end SSSP.Primitives
