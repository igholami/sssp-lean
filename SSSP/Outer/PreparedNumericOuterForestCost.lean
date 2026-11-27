import SSSP.Outer.StoredNumericForestLinearCost

/-! Complete physical-input cost for the retained numeric outer forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildPreparedNumericOuterForest buildStoredNumericGlobalClassForest
  buildStoredNumericNormalizedForest

theorem buildPreparedNumericOuterForest_cost_physical
    {G : PosGraph} {T : SpanningTree G.toMultigraph} (hN : (L G.n)^64<G.n)
    (D : OwnerDecomp G T ((L G.n)^64)) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1≤C_P) (hdP : 1≤d_P)
    (hdict : cert.dict.length≤C_dict*D.A.card*(L G.n)^2)
    (hP : cert.P≤(C_P : ℝ)*((L G.n : ℝ)^d_P))
    {tables : AuxEdgeTables D cert} {prep : StoredOuterGraphPreparation D cert hmst tables}
    {stars : PreparedNumericOuterStars prep} {columns : StoredNumericGridTables prep stars}
    {base : StoredNumericBaseWitnesses prep stars}
    (source : PreparedNumericOuterPartitionSource columns base)
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) (hcard : cuts.length=D.cutEdges.card) :
    ((buildPreparedNumericOuterForest source cuts hcuts).cost : ℝ)≤
      numericOuterForestConstant C_dict (220+d_P+Nat.clog 2 (C_P+2))*
        ((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let K :=220+d_P+Nat.clog 2 (C_P+2)
  let H : ℝ :=25+Real.logb 2 (K : ℝ)
  have hk : (1:ℝ)≤K :=by dsimp only [K];exact_mod_cast (by omega : 1≤220+d_P+Nat.clog 2 (C_P+2))
  have hlog :=Real.logb_nonneg (by norm_num : (1:ℝ)<2) hk
  have hH : 0≤H :=by dsimp only [H];linarith only [hlog]
  have hq :=outerNamedEventSearch_log_bound D cert
  have hqR : ((Nat.clog 2 (5*outerFExp D cert+3)+1 : ℕ) : ℝ)≤
      3+((Nat.clog 2 (Nat.clog 2 (outerFNat D cert+2)+1+2)+1 : ℕ) : ℝ) :=by
    exact_mod_cast (by omega : Nat.clog 2 (5*outerFExp D cert+3)+1≤3+(Nat.clog 2 (Nat.clog 2 (outerFNat D cert+2)+1+2)+1))
  have hl :=(outer_logF_bounds D cert C_P d_P hCP hdP hP).2
  have ht :=tau_ge_two G.n
  have hqbound : ((Nat.clog 2 (5*outerFExp D cert+3)+1 : ℕ) : ℝ)≤H*tau G.n :=by
    change ((Nat.clog 2 (Nat.clog 2 (outerFNat D cert+2)+1+2)+1 : ℕ) : ℝ)≤
      (20+Real.logb 2 (K : ℝ))*tau G.n at hl
    dsimp only [H]
    nlinarith only [hqR,hl,ht]
  have hqn :=mul_le_mul_of_nonneg_right hqbound (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hw :=buildStoredNumericForest_cost_work source.grid source.parts.partData hN cuts hcuts hcard
  dsimp only at hw
  rw [←buildPreparedNumericOuterForest_cost source cuts hcuts] at hw
  have hg :=numericGrid_cut_overhead_le_reference source.grid cuts hcard
  have hgR :=(Nat.cast_le (α:=ℝ)).mpr hg
  push_cast at hgR
  have href :=numericGridReferenceWork_le hN D cert hmst C_dict C_P d_P hCP hdP hdict hP
  have hm : (0:ℝ)≤G.m :=Nat.cast_nonneg _
  have hA : 0≤1000000+1000*H :=by positivity
  have hmajor :=mul_le_mul_of_nonneg_left
    (show (G.n : ℝ)*tau G.n≤(G.m : ℝ)+(G.n : ℝ)*tau G.n by linarith only [hm]) hA
  have hcut : (0:ℝ)≤((50+32*(Nat.clog 2 (source.grid.result.support.grid.len+2)+1) : ℕ) : ℝ)*cuts.length :=by positivity
  change ((buildPreparedNumericOuterForest source cuts hcuts).cost : ℝ)≤
    (1000000+1000*H+42*outerGridConstant C_dict K)*((G.m : ℝ)+(G.n : ℝ)*tau G.n)
  push_cast at hw hqn hcut
  nlinarith only [hw,hqn,hgR,href,hmajor,hcut]
end SSSP.Outer
