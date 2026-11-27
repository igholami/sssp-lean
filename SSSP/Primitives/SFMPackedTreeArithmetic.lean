import Mathlib.Tactic

/-! Arithmetic safety of the packed forward routing scan. These are erased
proofs of bounds on the counters actually maintained by word instructions. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem packedTree_room (slots width q base cursor : ℕ) (positive : 1≤width)
    (widthBound : width≤2*slots) (base_eq : base=q*width)
    (cursor_eq : cursor=q*(2*width-1)) (active : base<slots) :
    base+width≤2*slots ∧ cursor+(2*width-1)≤4*slots ∧ q<slots ∧ cursor<4*slots := by
  have qBound : q≤base := by
    rw [base_eq]
    calc q=q*1 := by omega
         _≤q*width := Nat.mul_le_mul_left q positive
  have padded : base+width≤2*slots := by
    by_cases zero : q=0
    · rw [base_eq,zero,Nat.zero_mul,Nat.zero_add]
      exact widthBound
    · have wBase : width≤base := by
        rw [base_eq]
        calc width=1*width := by omega
             _≤q*width := Nat.mul_le_mul_right width (by omega)
      omega
  have cursorBound : cursor≤2*base := by
    rw [cursor_eq,base_eq]
    calc q*(2*width-1)≤q*(2*width) := Nat.mul_le_mul_left q (Nat.sub_le _ _)
         _=2*(q*width) := by ring
  have nodePositive : 0<2*width-1 := by omega
  omega

theorem packedTree_advance (width q base cursor : ℕ) (base_eq : base=q*width)
    (cursor_eq : cursor=q*(2*width-1)) :
    base+width=(q+1)*width ∧ cursor+(2*width-1)=(q+1)*(2*width-1) := by
  constructor
  · rw [base_eq]
    ring
  · rw [cursor_eq]
    ring

theorem packedTree_high (slots width base : ℕ) (positive : 1≤width) (active : base<slots) :
    base<min (base+width) slots ∧ min (base+width) slots≤slots := by
  constructor
  · exact lt_min (by omega) active
  · exact Nat.min_le_right _ _

end SSSP.Primitives
