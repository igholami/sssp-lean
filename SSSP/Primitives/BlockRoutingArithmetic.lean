import Mathlib.Tactic

/-! Quotient/remainder invariants for the sequential block-routing scan. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem blockRoutingQuot_eq (B q r size : ℕ) (hB : 1≤B)
    (hsize : size=q*B+r) (hr : r<B) : size/B=q :=by
  rw [hsize,Nat.add_comm (q*B) r,Nat.add_mul_div_right r q (by omega),Nat.div_eq_of_lt hr]
  omega

theorem blockRoutingRem_eq (B q r size : ℕ) (hB : 1≤B)
    (hsize : size=q*B+r) (hr : r<B) : size%B=r :=by
  rw [hsize,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hr]

theorem blockRoutingEntry_eq (B q r start size : ℕ) (hB : 1≤B)
    (hsize : size=q*B+r) (hr : r<B) (hs : start=q*B) :
    (q,r,start)=(size/B,size%B,(size/B)*B) :=by
  rw [blockRoutingQuot_eq B q r size hB hsize hr,
    blockRoutingRem_eq B q r size hB hsize hr,hs]

theorem blockRoutingCeil_eq (B q r size : ℕ) (hB : 1≤B)
    (hsize : size=q*B+r) (hr : r<B) :
    (if r=0 then q else q+1)=(size+B-1)/B :=by
  by_cases hz : r=0
  · have he : q*B+r+B-1=(B-1)+q*B :=by omega
    rw [hsize,he,Nat.add_mul_div_right (B-1) q (by omega),Nat.div_eq_of_lt (by omega : B-1<B)]
    simp only [hz,ite_true,Nat.zero_add]
  · have hp : 1≤r :=by omega
    have he : q*B+r+B-1=(r-1)+(q+1)*B :=by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    rw [hsize,he,Nat.add_mul_div_right (r-1) (q+1) (by omega),Nat.div_eq_of_lt (by omega : r-1<B)]
    simp only [hz,ite_false,Nat.zero_add]

end SSSP.Primitives
