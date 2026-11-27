import SSSP.Outer.StoredNumericInnerForestCost
import SSSP.Outer.OuterSeparateCostBounds
import SSSP.Model.TauScaling

/-! The paper's aggregate selected-edge and part counts pay for the complete
executed inner reconstruction. No event-count or operation-count input is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp G T ((L G.n)^64)} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

theorem numericPartCount_pos : 1≤parts.components.size := by
  have h :=(parts.components.part (prep.radial.nativeEntry ⟨0,G.n_pos⟩)).isLt
  omega

theorem numericSelectedListCount_le :
    ((List.finRange stars.blocks.size).map (fun B =>(stars.trees B).selection.selected.length)).sum≤prep.special.size := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  exact numericSelectedEdgeCount_le

theorem buildStoredNumericInnerStream_cost_linear :
    (buildStoredNumericInnerStream prelude parts).cost≤
      (257+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*prep.special.size := by
  have hs :=buildStoredNumericInnerStream_cost prelude parts
  have hn :=stars.blocks.size_le
  have hm :=Nat.mul_le_mul_left (245+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))
    (numericSelectedListCount_le (stars:=stars))
  nlinarith only [hs,hn,hm]

theorem buildStoredNumericPrunedInnerForest_cost_physical (hN : (L G.n)^64<G.n) :
    ((buildStoredNumericPrunedInnerForest prelude parts).cost : ℝ)≤6000*((G.n : ℝ)*tau G.n) := by
  have hc :=buildStoredNumericPrunedInnerForest_cost prelude parts (numericPartCount_pos prelude parts)
  have hs :=buildStoredNumericInnerStream_cost_linear prelude parts
  have hn :=prep.special.size_le
  have hp :=parts.components.size_le.trans hn
  have hl :=(buildStoredNumericInnerStream_length prelude parts).trans (numericSelectedListCount_le (stars:=stars))
  have hlog :=outerSeparateSearch_le_tau D
  have hsteps :=outerSeparateSteps_le_linear D hN
  have huf :=(ufB1_le_ten_tau parts.components.size).trans
    (mul_le_mul_of_nonneg_left ((tau_mono hp).trans (tau_mul_le_twice 6 G.n (by decide))) (by norm_num : (0:ℝ)≤10))
  have hstreamNat :=hs.trans (Nat.mul_le_mul_left _ hn)
  have hstreamR : ((buildStoredNumericInnerStream prelude parts).cost : ℝ)≤
      (257+32*((Nat.clog 2 (outerSeparateSteps D+3)+1 : ℕ) : ℝ))*(6*(G.n : ℝ)) := by exact_mod_cast hstreamNat
  have hlogn :=mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hstream : ((buildStoredNumericInnerStream prelude parts).cost : ℝ)≤3500*((G.n : ℝ)*tau G.n) := by
    have ht :=mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
    nlinarith only [hstreamR,hlogn,ht]
  have hpartsR : (parts.components.size : ℝ)≤6*(G.n : ℝ) := by exact_mod_cast hp
  have hlenR : ((buildStoredNumericInnerStream prelude parts).val.events.length : ℝ)≤6*(G.n : ℝ) := by exact_mod_cast hl.trans hn
  have hstepsR : (outerSeparateSteps D : ℝ)≤13*(G.n : ℝ) := by exact_mod_cast hsteps
  have hufprod :=mul_le_mul_of_nonneg_left huf (Nat.cast_nonneg parts.components.size : (0:ℝ)≤_)
  have hpartstau :=mul_le_mul_of_nonneg_right hpartsR (tau_pos G.n).le
  have hn1 : (1:ℝ)≤G.n := by exact_mod_cast G.n_pos
  have ht :=mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hcR :=(Nat.cast_le (α:=ℝ)).mpr hc
  push_cast at hcR
  generalize hcost : (buildStoredNumericPrunedInnerForest prelude parts).cost=cost at hcR ⊢
  nlinarith only [hcR,hstream,hlenR,hstepsR,hufprod,hpartstau,hpartsR,hn1,ht]
end SSSP.Outer
