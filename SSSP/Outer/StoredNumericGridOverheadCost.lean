import SSSP.Outer.StoredNumericGridCost

/-! Actual sparse global-grid and retained-cut overhead, and the paper work
quantity's derived parameter bound. No operation count is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

private theorem sparseGridCutOverhead {c len grid cuts : ℕ}
 (hg : grid≤(5*c+1)*len) (hcuts : cuts≤len) :
 grid+(34+5*(Nat.clog 2 (grid+2)+1))*cuts≤
 3*(3*Nat.clog 2 (len+2)*len+(15+25*c)*len) := by
 have hm : grid+2≤(5*c+1)*(len+2) := by nlinarith only [hg]
 have hl := (Nat.clog_mono_right 2 hm).trans
  (clog_mul_pow_le (5*c+1) (len+2) (5*c+1) (le_of_lt Nat.lt_two_pow_self))
 have hc : 34+5*(Nat.clog 2 (grid+2)+1)≤44+25*c+5*Nat.clog 2 (len+2) := by omega
 have hp := Nat.mul_le_mul hc hcuts
 calc
  grid+(34+5*(Nat.clog 2 (grid+2)+1))*cuts≤
   (5*c+1)*len+(44+25*c+5*Nat.clog 2 (len+2))*len := Nat.add_le_add hg hp
  _≤3*(3*Nat.clog 2 (len+2)*len+(15+25*c)*len) := by
   nlinarith only [Nat.zero_le (c*len),Nat.zero_le (Nat.clog 2 (len+2)*len)]

theorem numericGrid_cut_overhead_le_reference
 {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
 {tables : AuxEdgeTables D cert} {prep : StoredOuterGraphPreparation D cert hmst tables}
 {stars : PreparedNumericOuterStars prep} {columns : StoredNumericGridTables prep stars}
 {base : StoredNumericBaseWitnesses prep stars}
 (prelude : StoredNumericGridPreparation columns base)
 (cuts : List (Fin G.m)) (hcuts : cuts.length=D.cutEdges.card) :
 prelude.result.support.grid.len+
  (50+32*(Nat.clog 2 (prelude.result.support.grid.len+2)+1))*cuts.length≤
 21*numericGridReferenceWork D cert := by
 have hlen : prelude.result.support.supports.length≤D.cutEdges.card+cert.dict.length := by
  rw [prelude.result.support.supports_eq,List.length_append,corridorSupports_length]
  have hh := nameSupports_length D cert prelude.result.support.lo prep.edges.nameMinimum
  omega
 have hg := prelude.result.support.grid_len.trans (Nat.mul_le_mul_left _ hlen)
 have hover := sparseGridCutOverhead hg (show cuts.length≤D.cutEdges.card+cert.dict.length by omega)
 have hw : 3*Nat.clog 2 (D.cutEdges.card+cert.dict.length+2)*(D.cutEdges.card+cert.dict.length)+
  (15+25*outerFExp D cert)*(D.cutEdges.card+cert.dict.length)≤numericGridReferenceWork D cert := by
  unfold numericGridReferenceWork
  dsimp only
  omega
 have legacy:=hover.trans (Nat.mul_le_mul_left 3 hw)
 nlinarith only [legacy,Nat.zero_le prelude.result.support.grid.len,Nat.zero_le cuts.length,
   Nat.zero_le (Nat.clog 2 (prelude.result.support.grid.len+2)*cuts.length)]

 theorem numericGridReferenceWork_le
    {G : PosGraph} {T : SpanningTree G.toMultigraph} (hN : (L G.n)^64<G.n)
    (D : OwnerDecomp G T ((L G.n)^64)) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1≤C_P) (hdP : 1≤d_P)
    (hdict : cert.dict.length≤C_dict*D.A.card*(L G.n)^2)
    (hP : cert.P≤(C_P : ℝ)*((L G.n : ℝ)^d_P))
    :
    (numericGridReferenceWork D cert : ℝ)≤
      outerGridConstant C_dict (220+d_P+Nat.clog 2 (C_P+2))*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  set K := 220+d_P+Nat.clog 2 (C_P+2) with hK
  set logF := Nat.clog 2 (outerFNat D cert+2)+1 with hlogF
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
  have hnat := hw'
  have hreal : (numericGridReferenceWork D cert : ℝ)≤
      (1100*(G.m : ℝ)+((7000+400*(C_dict+1)*(1+K+Nat.clog 2 (4*(C_dict+2))) : ℕ) : ℝ)*G.n+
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
  change (numericGridReferenceWork D cert : ℝ)≤_ at hreal
  change (numericGridReferenceWork D cert : ℝ)≤(1100*(G.m : ℝ)+A*G.n+_) at hreal
  nlinarith

end SSSP.Outer
