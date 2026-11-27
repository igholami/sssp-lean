import SSSP.Outer.StoredNumericForestCost
import SSSP.Outer.StoredNumericInnerLinearCost
import SSSP.Outer.StoredNumericGridOverheadCost
import SSSP.Outer.PreparedNumericOuterForest
import SSSP.Outer.PreparedOuterEventCost

/-! The complete executed outer forest has the paper's physical input bound.
The sparse grid and corridor searches are paid by their actual setup work. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredNumericGlobalTerminals
  buildStoredNumericGlobalEvents buildStoredNumericNormalizedForest buildStoredNumericGraftedForest
  buildStoredNumericPrunedInnerForest buildStoredNumericInnerStream
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp G T ((L G.n)^64)} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

theorem buildStoredNumericForest_cost_work (hN : (L G.n)^64<G.n)
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) (hcard : cuts.length=D.cutEdges.card) :
    let global :=buildStoredNumericGlobalClassForest prelude parts cuts hcuts
    ((global.cost+(buildStoredNumericNormalizedForest global.val).cost : ℕ) : ℝ)≤
      1000000*((G.n : ℝ)*tau G.n)+
      1000*((Nat.clog 2 (5*outerFExp D cert+3)+1 : ℕ) : ℝ)*G.n+
      2*prelude.result.support.grid.len+
      ((50+32*(Nat.clog 2 (prelude.result.support.grid.len+2)+1) : ℕ) : ℝ)*cuts.length := by
  dsimp only
  let terminals :=buildStoredNumericGlobalTerminals prelude parts
  let events :=buildStoredNumericGlobalEvents prelude parts terminals.val cuts hcuts
  let global :=buildStoredNumericGlobalClassForest prelude parts cuts hcuts
  let normalized :=buildStoredNumericNormalizedForest global.val
  let count :=terminals.val.partition.size+G.n
  have hn :=prep.special.size_le
  have hp :=parts.components.size_le.trans hn
  have hterm : terminals.val.partition.size≤parts.components.size :=terminals.val.partition.size_le
  have hcount : count≤7*G.n := by dsimp only [count];omega
  have hcut : cuts.length≤G.n := by
    rw [hcard]
    exact (outer_cutEdges_card_le D).trans (by simpa using Finset.card_le_univ D.A)
  have hselected :=numericSelectedListCount_le (stars:=stars)
  have hel :=buildStoredNumericGlobalEvents_length prelude parts terminals.val cuts hcuts
  change events.val.length≤_ at hel
  have hlen : events.val.length≤13*G.n :=by omega
  have hgc :=buildStoredNumericGlobalClassForest_cost prelude parts cuts hcuts
  change global.cost≤terminals.cost+events.cost+2*prelude.result.support.grid.len+119*events.val.length+
    3*count*ufB1 count+40*count+1+1100*treeQueryOverhead*(count+events.val.length+1) at hgc
  have hec :=buildStoredNumericGlobalEvents_cost prelude parts terminals.val cuts hcuts
  change events.cost≤_ at hec
  have hblocks :=stars.blocks.size_le
  have hmul :=Nat.mul_le_mul_left (76+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)) hselected
  have hmulN :=Nat.mul_le_mul_left (152+64*(Nat.clog 2 (5*outerFExp D cert+3)+1)) hn
  have hework : events.cost≤
    (919+384*(Nat.clog 2 (5*outerFExp D cert+3)+1))*G.n+
      (50+32*(Nat.clog 2 (prelude.result.support.grid.len+2)+1))*cuts.length :=by
    nlinarith only [hec,hblocks,hmul,hmulN,hn]
  have htc :=buildStoredNumericGlobalTerminals_cost prelude parts (numericPartCount_pos prelude parts)
  change (terminals.cost : ℝ)≤_ at htc
  have hNs :=(tau_mono hn).trans (tau_six_mul_le G.n)
  have hNt :=mul_le_mul_of_nonneg_left hNs (Nat.cast_nonneg prep.special.size : (0:ℝ)≤_)
  have hnR : (prep.special.size : ℝ)≤6*(G.n : ℝ) :=by exact_mod_cast hn
  have hNn :=mul_le_mul_of_nonneg_right hnR (tau_pos G.n).le
  have htwork : (terminals.cost : ℝ)≤3600*((G.n : ℝ)*tau G.n) :=by
    nlinarith only [htc,hNt,hNn]
  have hic :=buildStoredNumericPrunedInnerForest_cost_physical prelude parts hN
  have hng :=buildStoredNumericGraftedForest_cost global.val
  have hnn :=buildStoredNumericNormalizedForest_cost global.val
  rw [StoredNumericGlobalClassForest.records_length] at hng
  have hnorm : normalized.cost≤(buildStoredNumericPrunedInnerForest prelude parts).cost+
      192*(count+events.val.length)+816*parts.components.size+11 :=by
    change (buildStoredNumericGraftedForest global.val).cost≤
      (buildStoredNumericPrunedInnerForest prelude parts).cost+192*(count+events.val.length)+478*parts.components.size+6 at hng
    change normalized.cost≤(buildStoredNumericGraftedForest global.val).cost+338*parts.components.size+5 at hnn
    omega
  have huf :=(ufB1_le_ten_tau count).trans
    (mul_le_mul_of_nonneg_left ((tau_mono hcount).trans (tau_mul_le_twice 7 G.n (by decide))) (by norm_num : (0:ℝ)≤10))
  have hufprod :=mul_le_mul_of_nonneg_left huf (Nat.cast_nonneg count : (0:ℝ)≤_)
  have hcountR : (count : ℝ)≤7*(G.n : ℝ) :=by exact_mod_cast hcount
  have hcounttau :=mul_le_mul_of_nonneg_right hcountR (tau_pos G.n).le
  have hlenR : (events.val.length : ℝ)≤13*(G.n : ℝ) :=by exact_mod_cast hlen
  have hpartsR : (parts.components.size : ℝ)≤6*(G.n : ℝ) :=by exact_mod_cast hp
  have hn1 : (1:ℝ)≤G.n :=by exact_mod_cast G.n_pos
  have ht :=mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hgcR :=(Nat.cast_le (α:=ℝ)).mpr hgc
  have heworkR :=(Nat.cast_le (α:=ℝ)).mpr hework
  have hnormR :=(Nat.cast_le (α:=ℝ)).mpr hnorm
  simp only [treeQueryOverhead] at hgcR
  push_cast at hgcR heworkR hnormR ⊢
  change (global.cost : ℝ)+(normalized.cost : ℝ)≤_
  nlinarith only [hgcR,heworkR,hnormR,htwork,hic,hufprod,hcounttau,hlenR,hpartsR,hcountR,hn1,ht,
    Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 (5*outerFExp D cert+3)+1)]

noncomputable def numericOuterForestConstant (C_dict K : ℕ) : ℝ :=
  1000000+1000*(25+Real.logb 2 (K : ℝ))+42*outerGridConstant C_dict K

end SSSP.Outer
