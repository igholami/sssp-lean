import SSSP.Local.BlockAlignmentConstruction

/-! The retained local pivot count absorbs all catalogue sorting and narrow
support-grid preparation work. These are size inequalities, not cost axioms. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem runtimeNamedSupportWork_local_linear (N blocks keys gridLen : ℕ)
    (hlarge : 2*(L N)^4< N) (hb : blocks≤4*N) (hkN : keys≤2*N)
    (hk : keys≤4*(1+N/(L N)^4)) (hg : gridLen≤(26*L N+1)*keys) :
    ((Nat.log 2 blocks+1)*(100*(Nat.log 2 N+1)+73)+11+
      160*(Nat.log 2 N+1)+126+3*Nat.clog 2 (keys+2)+61+5*(26*L N+1)+
      64*(Nat.clog 2 (gridLen+2)+1))*keys≤20000*N := by
  have hL := L_ge_one N
  have hLsq : 1≤(L N)^2 := one_le_pow₀ hL
  have hLfour : (L N)^2≤(L N)^4 := by nlinarith
  have hLN : (L N)^2≤ N := by omega
  have hLN' : L N≤ N := by nlinarith
  have hnPow : N+2≤2^(L N) := Nat.le_pow_clog (by decide) (N+2)
  have hbPow : blocks≤2^(L N+2) := by
    calc
      blocks≤4*(N+2) := by omega
      _ ≤4*2^(L N) := Nat.mul_le_mul_left _ hnPow
      _ =2^(L N+2) := by rw [pow_add];norm_num;ring
  have hlogB : Nat.log 2 blocks+1≤4*L N := by
    have h1 := Nat.log_le_clog 2 blocks
    have h2 : Nat.clog 2 blocks≤ L N+2 := Nat.clog_le_of_le_pow hbPow
    omega
  have hlogN : Nat.log 2 N≤ L N :=
    (Nat.log_le_clog 2 N).trans (Nat.clog_mono_right 2 (by omega))
  have hkeyPow : keys+2≤2^(L N+2) := by
    calc
      keys+2≤4*(N+2) := by omega
      _ ≤4*2^(L N) := Nat.mul_le_mul_left _ hnPow
      _ =2^(L N+2) := by rw [pow_add];norm_num;ring
  have hlogK : Nat.clog 2 (keys+2)≤3*L N := by
    have h := Nat.clog_le_of_le_pow hkeyPow
    omega
  have hg1 : gridLen+2≤64*(N+2)^2 := by
    have hm := Nat.mul_le_mul (show 26*L N+1≤27*N by omega) hkN
    nlinarith
  have hgPow : gridLen+2≤2^(2*L N+6) := by
    have hp := Nat.pow_le_pow_left hnPow 2
    have he : (2^(L N))^2=2^(2*L N) := by rw [←pow_mul,Nat.mul_comm]
    rw [he] at hp
    calc
      gridLen+2≤64*(N+2)^2 := hg1
      _ ≤64*2^(2*L N) := Nat.mul_le_mul_left _ hp
      _ =2^(2*L N+6) := by rw [pow_add];norm_num;ring
  have hlogG : Nat.clog 2 (gridLen+2)≤8*L N := by
    have h := Nat.clog_le_of_le_pow hgPow
    omega
  have hcharge : 100*(Nat.log 2 N+1)+73≤273*L N := by omega
  have hproduct := Nat.mul_le_mul hlogB hcharge
  have hcoeff : (Nat.log 2 blocks+1)*(100*(Nat.log 2 N+1)+73)+11+
      160*(Nat.log 2 N+1)+126+3*Nat.clog 2 (keys+2)+61+5*(26*L N+1)+
      64*(Nat.clog 2 (gridLen+2)+1)≤2500*(L N)^2 := by nlinarith
  have hquot : N/(L N)^4*(L N)^2≤ N :=
    (Nat.mul_le_mul_left (N/(L N)^4) hLfour).trans (Nat.div_mul_le_self N ((L N)^4))
  have hkeyprod : keys*(L N)^2≤8*N := by
    have hm := Nat.mul_le_mul_right ((L N)^2) hk
    nlinarith
  have hwork := Nat.mul_le_mul_right keys hcoeff
  nlinarith
end SSSP.Local
