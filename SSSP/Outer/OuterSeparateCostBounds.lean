import SSSP.Outer.OuterBlockGrids
import SSSP.Model.Asymptotics

/-! Parameter bounds for the actual separate-grid construction. These are
consequences of b=L(N)^64 and h=b+1, independent of any operation budget. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
 (D : OwnerDecomp G T ((L G.n)^64))

theorem outerSeparateSteps_le_linear (hN : (L G.n)^64<G.n) :
 outerSeparateSteps D≤13*G.n := by
 have hn : 1≤G.n := G.n_pos
 have hh : D.h≤G.n := by change (L G.n)^64+1≤G.n;omega
 have hp : G.n≤2^G.n := le_of_lt (Nat.lt_two_pow_self (n:=G.n))
 have hs : 8*16^2*D.h+1≤2^(12+G.n) := by
  calc
   8*16^2*D.h+1≤4096*G.n := by norm_num at *;omega
   _≤4096*2^G.n := Nat.mul_le_mul_left _ hp
   _=2^(12+G.n) := by rw [pow_add];norm_num
 have hc := Nat.clog_le_of_le_pow hs
 change Nat.clog 2 (8*16^2*D.h+1)≤13*G.n
 omega

theorem outerSeparateSteps_le_logL :
 outerSeparateSteps D≤13+64*Nat.clog 2 (L G.n+2) := by
 have hL : 1≤L G.n := L_ge_one G.n
 have hone : 1≤(L G.n)^64 := one_le_pow₀ hL
 have hpow : (L G.n)^64≤(L G.n+2)^64 := Nat.pow_le_pow_left (by omega) _
 have hb : (L G.n+2)^64≤(2^Nat.clog 2 (L G.n+2))^64 :=
  Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
 have hs : 8*16^2*D.h+1≤2^(13+64*Nat.clog 2 (L G.n+2)) := by
  calc
   8*16^2*D.h+1≤8192*(L G.n+2)^64 := by
    change 8*16^2*((L G.n)^64+1)+1≤_
    norm_num at *
    omega
   _≤8192*(2^Nat.clog 2 (L G.n+2))^64 := Nat.mul_le_mul_left _ hb
   _=2^(13+64*Nat.clog 2 (L G.n+2)) := by
    rw [←pow_mul,pow_add]
    norm_num
    rw [Nat.mul_comm (Nat.clog 2 (L G.n+2)) 64]
 exact Nat.clog_le_of_le_pow hs

theorem outerSeparateSearch_le_loglogL :
 Nat.clog 2 (outerSeparateSteps D+3)+1≤
 8+Nat.clog 2 (Nat.clog 2 (L G.n+2)+2) := by
 have hs := outerSeparateSteps_le_logL D
 have hp := Nat.le_pow_clog (by decide : 1<2) (Nat.clog 2 (L G.n+2)+2)
 have hbound : outerSeparateSteps D+3≤
  2^(7+Nat.clog 2 (Nat.clog 2 (L G.n+2)+2)) := by
  calc
   outerSeparateSteps D+3≤128*(Nat.clog 2 (L G.n+2)+2) := by omega
   _≤128*2^Nat.clog 2 (Nat.clog 2 (L G.n+2)+2) := Nat.mul_le_mul_left _ hp
   _=2^(7+Nat.clog 2 (Nat.clog 2 (L G.n+2)+2)) := by rw [pow_add];norm_num
 have hc := Nat.clog_le_of_le_pow hbound
 omega

theorem outerSeparateSearch_le_tau :
 ((Nat.clog 2 (outerSeparateSteps D+3)+1 : ℕ) : ℝ)≤14*tau G.n := by
 have hs := outerSeparateSearch_le_loglogL D
 have hsR : ((Nat.clog 2 (outerSeparateSteps D+3)+1 : ℕ) : ℝ)≤
  8+(Nat.clog 2 (Nat.clog 2 (L G.n+2)+2) : ℝ) := by exact_mod_cast hs
 have ht := clog_clog_L_le_tau G.n
 have ht2 := tau_ge_two G.n
 linarith only [hsR,ht,ht2]
end SSSP.Outer
