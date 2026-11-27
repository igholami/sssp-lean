import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! The paper's dyadic level accounting, expressed entirely in propositions.
A physical split establishes the pointwise level inequality from its retained
member pointers. Summing it pays for the single exposed interval. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem sfm_interval_indicator_sum {slots lower upper : ℕ} (bounded : upper≤ slots) :
    (∑ i : Fin slots,if lower≤ i.val ∧ i.val< upper then 1 else 0)=upper-lower := by
  rw [Finset.sum_boole,Nat.cast_id]
  have image : Finset.univ.filter (fun i : Fin slots=>lower≤ i.val ∧ i.val< upper)=
      (Finset.Ico lower upper).attach.image (fun x=>
        (⟨x.val,by have bound: x.val< upper:=(Finset.mem_Ico.mp x.property).2;omega⟩:Fin slots)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_attach,
      Finset.mem_Ico,Subtype.exists]
    constructor
    · intro member
      exact ⟨i.val,member,by ext;rfl⟩
    · rintro ⟨j,member,rfl⟩
      exact member
  rw [image,Finset.card_image_of_injective]
  · simp [Nat.card_Ico]
  · intro i j same
    apply Subtype.ext
    exact congrArg Fin.val same

theorem sfm_level_sum_drop {slots lower upper : ℕ} (bounded : upper≤ slots)
    (before after : Fin slots→ℕ)
    (pointwise : ∀ i,after i+(if lower≤ i.val ∧ i.val< upper then 1 else 0)≤ before i) :
    (∑ i,after i)+(upper-lower)≤∑ i,before i := by
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pointwise i)
  rw [Finset.sum_add_distrib,sfm_interval_indicator_sum bounded] at sum
  exact sum

end SSSP.Primitives
