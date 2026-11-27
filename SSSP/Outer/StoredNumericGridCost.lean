import SSSP.Outer.StoredNumericSupportPreparation
import SSSP.Outer.OuterHierarchyBounds

/-! Bound the actual returned-ID grid passes by twice the already established
paper work bound, using only the actual state/block size certificates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

noncomputable def numericGridReferenceWork {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) : ℕ :=
  let c := outerFExp D cert
  let k := cert.dict.length
  let nb := 4*G.n
  let len := D.cutEdges.card+k
  1100*G.m+1200*G.n+1200*nb+3+2*k+
    k*((Nat.log 2 nb+1)*(2*c+1)+9)+(6+3*c)*k+
    (3*Nat.clog 2 (len+2)*len+(15+25*c)*len)+
    k*(3*c+10*(Nat.clog 2 ((5*c+1)*len+2)+1)+7)+
    nb*(5*Nat.clog 2 (5*c+3)+13)

 theorem numericGridWork_comparison {n m k nb cut c : ℕ} (hn : 1≤n) (hnb : nb≤6*n) :
    1142*nb+k*((Nat.log 2 nb+1)*(2*c+1)+9)+
      (10*nb+(6+3*c)*k+5*m+
        (3*Nat.clog 2 (cut+k+2)*(cut+k)+(15+25*c)*(cut+k))+
        k*(3*c+10*(Nat.clog 2 ((5*c+1)*(cut+k)+2)+1)+7)+
        nb*(5*Nat.clog 2 (5*c+3)+13))≤
      2*(1100*m+1200*n+1200*(4*n)+3+2*k+
        k*((Nat.log 2 (4*n)+1)*(2*c+1)+9)+(6+3*c)*k+
        (3*Nat.clog 2 (cut+k+2)*(cut+k)+(15+25*c)*(cut+k))+
        k*(3*c+10*(Nat.clog 2 ((5*c+1)*(cut+k)+2)+1)+7)+
        (4*n)*(5*Nat.clog 2 (5*c+3)+13)) := by
  have hnb8 : nb≤(4*n)*2 := by omega
  have hlogMul : Nat.log 2 ((4*n)*2)=Nat.log 2 (4*n)+1 :=
    Nat.log_mul_base (by norm_num) (by omega)
  have hlog : Nat.log 2 nb+1≤2*(Nat.log 2 (4*n)+1) := by
    have hh := Nat.log_mono_right hnb8 (b:=2)
    rw [hlogMul] at hh
    omega
  have hmul := Nat.mul_le_mul_right (2*c+1) hlog
  have hterm := Nat.mul_le_mul_left k (Nat.add_le_add_right hmul 9)
  have halign : k*((Nat.log 2 nb+1)*(2*c+1)+9)≤2*(k*((Nat.log 2 (4*n)+1)*(2*c+1)+9)) := by
    nlinarith
  have hcut := Nat.mul_le_mul_right (5*Nat.clog 2 (5*c+3)+13) hnb8
  have hc1 : (6+3*c)*k≤2*((6+3*c)*k) := by omega
  have hc2 : (3*Nat.clog 2 (cut+k+2)*(cut+k)+(15+25*c)*(cut+k))≤
      2*(3*Nat.clog 2 (cut+k+2)*(cut+k)+(15+25*c)*(cut+k)) := by omega
  have hc3 : k*(3*c+10*(Nat.clog 2 ((5*c+1)*(cut+k)+2)+1)+7)≤
      2*(k*(3*c+10*(Nat.clog 2 ((5*c+1)*(cut+k)+2)+1)+7)) := by omega
  nlinarith

 theorem buildStoredNumericGridPreparation_cost_reference
    {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
    {tables : AuxEdgeTables D cert} {prep : StoredOuterGraphPreparation D cert hmst tables}
    {stars : PreparedNumericOuterStars prep} (columns : StoredNumericGridTables prep stars)
    (base : StoredNumericBaseWitnesses prep stars) :
    (buildStoredNumericGridPreparation columns base).cost≤200*numericGridReferenceWork D cert := by
  have h := buildStoredNumericGridPreparation_cost columns base
  have hb := stars.blocks.size_le.trans prep.special.size_le
  have hwork := numericGridWork_comparison (m:=G.m) (k:=cert.dict.length)
    (cut:=D.cutEdges.card) (c:=outerFExp D cert) G.n_pos hb
  unfold numericSupportWork at h
  dsimp only at h
  unfold numericGridReferenceWork
  dsimp only
  have hh:=Nat.mul_le_mul_left 100 hwork
  omega

 theorem buildStoredNumericGridPreparation_cost_le
    {G : PosGraph} {T : SpanningTree G.toMultigraph} (hN : (L G.n)^64<G.n)
    (D : OwnerDecomp G T ((L G.n)^64)) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1≤C_P) (hdP : 1≤d_P)
    (hdict : cert.dict.length≤C_dict*D.A.card*(L G.n)^2)
    (hP : cert.P≤(C_P : ℝ)*((L G.n : ℝ)^d_P))
    {tables : AuxEdgeTables D cert} {prep : StoredOuterGraphPreparation D cert hmst tables}
    {stars : PreparedNumericOuterStars prep} (columns : StoredNumericGridTables prep stars)
    (base : StoredNumericBaseWitnesses prep stars) :
    ((buildStoredNumericGridPreparation columns base).cost : ℝ)≤
      2*outerGridConstant C_dict (220+d_P+Nat.clog 2 (C_P+2))*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  set K := 220+d_P+Nat.clog 2 (C_P+2) with hK
  set logF := Nat.clog 2 (outerFNat D cert+2)+1 with hlogF
  have hraw := buildStoredNumericGridPreparation_cost_reference columns base
  have hbnds := outer_logF_bounds D cert C_P d_P hCP hdP hP
  have hL := L_ge_one G.n
  have hn := G.n_pos
  have hn2 : G.n+2≤2^L G.n := Nat.le_pow_clog (by norm_num) _
  have hlogFNat : logF≤K*L G.n := by
    have hh := hbnds.1
    have : ((Nat.clog 2 (outerFNat D cert+2)+1 : ℕ) : ℝ)≤((K*L G.n : ℕ) : ℝ) := by
      rw [hK]
      push_cast at hh ⊢
      linarith
    exact_mod_cast this
  have hc : outerFExp D cert+1≤logF := by have hh := outerFExp_lt_logF D cert;omega
  have hlog : Nat.log 2 (4*G.n)+1≤L G.n+3 := by
    have hlt : 4*G.n<2^(L G.n+2) := by rw [pow_add];omega
    have hh := Nat.log_lt_of_lt_pow (by omega : 4*G.n≠0) hlt
    omega
  have hA := D.A_card_le
  have hcut := outer_cutEdges_card_le D
  have hk : cert.dict.length≤C_dict*(2*(1+G.n/(L G.n)^64))*(L G.n)^2 :=
    hdict.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA))
  have hw := outerGridWork_nat (m:=G.m) (nb:=4*G.n) (Nst:=0) (c:=outerFExp D cert) (K:=K) (Cd:=C_dict)
    hL (1+G.n/(L G.n)^64) (pivot_polylog_le_linear G.n hN) hk (hcut.trans hA) hc hlogFNat
    (le_refl _) (Nat.zero_le _) hlog hn2 hn
  have hw' : numericGridReferenceWork D cert≤
      1100*G.m+(7000+400*(C_dict+1)*(1+K+Nat.clog 2 (4*(C_dict+2))))*G.n+
        20*G.n*(Nat.clog 2 (logF+2)+1) := by
    simpa only [numericGridReferenceWork,Nat.mul_zero,Nat.add_zero] using hw
  have hnat := hraw.trans (Nat.mul_le_mul_left 200 hw')
  have hreal : ((buildStoredNumericGridPreparation columns base).cost : ℝ)≤
      200*(1100*(G.m : ℝ)+((7000+400*(C_dict+1)*(1+K+Nat.clog 2 (4*(C_dict+2))) : ℕ) : ℝ)*G.n+
        20*(G.n : ℝ)*((Nat.clog 2 (logF+2)+1 : ℕ) : ℝ)) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr hnat
    push_cast at hh ⊢
    linarith
  have htau := tau_ge_two G.n
  have hnR : (0:ℝ)≤G.n := Nat.cast_nonneg _
  have hmR : (0:ℝ)≤G.m := Nat.cast_nonneg _
  have hKpos : (1:ℝ)≤(K : ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hlogK : 0≤Real.logb 2 (K : ℝ) := Real.logb_nonneg (by norm_num) hKpos
  have hll : ((Nat.clog 2 (logF+2)+1 : ℕ) : ℝ)≤(20+Real.logb 2 (K : ℝ))*tau G.n := by
    have hh := hbnds.2
    simpa only [hK,hlogF] using hh
  set A : ℝ := ((7000+400*(C_dict+1)*(1+K+Nat.clog 2 (4*(C_dict+2))) : ℕ) : ℝ) with hAdef
  have hAge : (7000:ℝ)≤A := by rw [hAdef];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) C_dict]
  have hconst : outerGridConstant C_dict K=100*(A+20*(20+Real.logb 2 (K : ℝ))) := by
    unfold outerGridConstant
    rw [hAdef]
    push_cast
    ring
  have hnt : (G.n : ℝ)≤(G.n : ℝ)*tau G.n := by nlinarith
  have h1 : 20*(G.n : ℝ)*((Nat.clog 2 (logF+2)+1 : ℕ) : ℝ)≤
      20*(20+Real.logb 2 (K : ℝ))*((G.n : ℝ)*tau G.n) := by
    have hh := mul_le_mul_of_nonneg_left hll (show (0:ℝ)≤20*G.n by positivity)
    linarith
  have h2 : A*(G.n : ℝ)≤A*((G.n : ℝ)*tau G.n) := mul_le_mul_of_nonneg_left hnt (by linarith)
  have h3 : 1100*(G.m : ℝ)≤A*(G.m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hmR
  have h4 : 0≤20*(20+Real.logb 2 (K : ℝ))*(G.m : ℝ) := by positivity
  rw [hconst]
  change ((buildStoredNumericGridPreparation columns base).cost : ℝ)≤_ at hreal
  change ((buildStoredNumericGridPreparation columns base).cost : ℝ)≤200*(1100*(G.m : ℝ)+A*G.n+_) at hreal
  nlinarith

end SSSP.Outer
