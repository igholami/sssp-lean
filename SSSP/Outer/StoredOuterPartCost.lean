import SSSP.Outer.OuterAtoms
import SSSP.Outer.OuterGridConstructionCost
import SSSP.Outer.BlockMSTConstruction
import SSSP.Model.TauScaling

/-! Costs of the actual selected-edge scan and union-find outer partition.
Every bound retains the block MST selection, cutoff comparisons, record copies,
and component-label/representative-packing traces used by the constructors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterBlockSelections
  buildStoredOuterPartEdges buildDenseComponentPartition
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

theorem buildOuterBlockSelections_cost :
    ((buildOuterBlockSelections D cert hmst).cost : ℝ) ≤
      200000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let P := outerRadialParams D cert hmst
  have hsumN := sum_blockSize_eq P
  have hcard := P.card_stateVertex_le
  have hsumM := sum_blockMultigraph_edges_le P
  have hpm := outerPrunedGraph_m_le D cert hmst
  have hsize : ∀ B, blockSize P B ≤ 4*G.n := by
    intro B
    have hh : blockSize P B ≤ ∑ C : Fin P.numBlocks, blockSize P C :=
      Finset.single_le_sum (fun C _ => Nat.zero_le _) (Finset.mem_univ B)
    change Fintype.card (StateVertex P) ≤ 4*G.n at hcard
    omega
  have ht : ∀ B, tau (blockMultigraph P B).n ≤ 2*tau G.n := by
    intro B
    exact (tau_mono (hsize B)).trans (SSSP.Model.tau_four_mul_le G.n)
  have hmR : (∑ B : Fin P.numBlocks, ((blockMultigraph P B).m : ℝ)) ≤ 64*(G.m : ℝ) := by
    exact_mod_cast hsumM.trans (Nat.mul_le_mul_left 64 hpm)
  have hnR : (∑ B : Fin P.numBlocks, (blockSize P B : ℝ)) ≤ 4*(G.n : ℝ) := by
    have hh : (∑ B : Fin P.numBlocks, blockSize P B) ≤ 4*G.n := by
      rw [hsumN]
      exact hcard
    exact_mod_cast hh
  have hbR : (P.numBlocks : ℝ) ≤ 4*(G.n : ℝ) := by
    exact_mod_cast outer_numBlocks_le D cert hmst
  have hwork : (∑ B : Fin P.numBlocks,
      ((buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)).cost : ℝ)) ≤
      2013*(64*(G.m : ℝ)+8*(G.n : ℝ)*tau G.n) := by
    calc
      _ ≤ ∑ B : Fin P.numBlocks, 2013*(((blockMultigraph P B).m : ℝ)+
          (blockSize P B : ℝ)*(2*tau G.n)) := by
        apply Finset.sum_le_sum
        intro B _
        have hc := buildMSTSelection_cost (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)
        have hmul := mul_le_mul_of_nonneg_left (ht B) (Nat.cast_nonneg (blockSize P B) : (0:ℝ) ≤ _)
        exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hmul _) (by norm_num))
      _ = 2013*((∑ B : Fin P.numBlocks, ((blockMultigraph P B).m : ℝ))+
          (∑ B : Fin P.numBlocks, (blockSize P B : ℝ))*(2*tau G.n)) := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right hnR (show 0 ≤ 2*tau G.n by linarith [tau_ge_two G.n])
        nlinarith
  have hcost : (buildOuterBlockSelections D cert hmst).cost = 2*P.numBlocks+
      ∑ B : Fin P.numBlocks,
        (buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)).cost := by
    unfold buildOuterBlockSelections
    rw [buildDependentTable_cost,←List.ofFn_eq_map,List.sum_ofFn]
  rw [hcost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  have hτ := tau_ge_two G.n
  have hn0 : (0:ℝ) ≤ G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ G.m := Nat.cast_nonneg _
  nlinarith

/-- The scan cost is bounded for the returned selected edge lists, without
assuming an externally provided MST or an externally supplied component map. -/
theorem buildStoredOuterPartEdges_cost {n : ℕ} (index : AugState D cert hmst ≃ Fin n) :
    ((buildStoredOuterPartEdges D cert hmst ctx index).cost : ℝ) ≤
      202000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let P := outerRadialParams D cert hmst
  let trees := (buildOuterBlockSelections D cert hmst).val
  have hselected : (∑ B : Fin P.numBlocks, (trees B).selected.length) ≤
      ∑ B : Fin P.numBlocks, (blockMultigraph P B).m := by
    apply Finset.sum_le_sum
    intro B _
    simpa only [Fintype.card_fin] using (trees B).selected_nodup.length_le_card
  have hsumM := (sum_blockMultigraph_edges_le P).trans
    (Nat.mul_le_mul_left 64 (outerPrunedGraph_m_le D cert hmst))
  have hs := readOuterPartBlockList_cost D cert hmst ctx index trees (List.finRange P.numBlocks)
  simp only [List.length_finRange] at hs
  change (readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost ≤
    2*P.numBlocks+13*((List.finRange P.numBlocks).map (fun B => (trees B).selected.length)).sum at hs
  rw [←List.ofFn_eq_map,List.sum_ofFn] at hs
  change (readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost ≤
    2*P.numBlocks+13*(∑ B : Fin P.numBlocks, (trees B).selected.length) at hs
  have hsN : (readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost ≤
      2*(4*G.n)+13*(64*G.m) := by
    have hb := outer_numBlocks_le D cert hmst
    change P.numBlocks ≤ 4*G.n at hb
    exact hs.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hb)
      (Nat.mul_le_mul_left 13 (hselected.trans hsumM)))
  have hsR : ((readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost : ℝ) ≤
      8*(G.n : ℝ)+832*(G.m : ℝ) := by
    have hh : (readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost ≤
        8*G.n+832*G.m := by nlinarith [hsN]
    exact_mod_cast hh
  have hc := buildOuterBlockSelections_cost D cert hmst
  unfold buildStoredOuterPartEdges
  rw [Comp.bind_cost',Nat.cast_add]
  change ((buildOuterBlockSelections D cert hmst).cost : ℝ)+
    ((readOuterPartBlockList D cert hmst ctx index trees (List.finRange P.numBlocks)).cost : ℝ) ≤ _
  have hτ := tau_ge_two G.n
  have hn0 : (0:ℝ) ≤ G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ G.m := Nat.cast_nonneg _
  nlinarith

theorem outerPartConstruction_cost :
    ((outerPartConstruction D cert hmst ctx).cost : ℝ) ≤
      220000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let DS := outerStateGraph D cert hmst
  let edges := buildStoredOuterPartEdges D cert hmst ctx (outerStateEquiv D cert hmst)
  have hpos : 1 ≤ DS.N :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (outerNativeIn D cert hmst ⟨0,G.n_pos⟩).isLt)
  have hcomponents := buildDenseComponentPartition_cost hpos edges.val
  have hlen := buildStoredOuterPartEdges_length_le D cert hmst ctx (outerStateEquiv D cert hmst)
  have hsumM := (sum_blockMultigraph_edges_le (outerRadialParams D cert hmst)).trans
    (Nat.mul_le_mul_left 64 (outerPrunedGraph_m_le D cert hmst))
  have heR : (edges.val.length : ℝ) ≤ 64*(G.m : ℝ) := by
    exact_mod_cast hlen.trans hsumM
  have hN := outerStateGraph_N_le D cert hmst
  have hNR : (DS.N : ℝ) ≤ 6*(G.n : ℝ) := by exact_mod_cast hN
  have ht : tau DS.N ≤ 2*tau G.n :=
    (tau_mono hN).trans (SSSP.Model.tau_six_mul_le G.n)
  have hmul : (DS.N : ℝ)*tau DS.N ≤ 12*(G.n : ℝ)*tau G.n := by
    calc
      _ ≤ (6*(G.n : ℝ))*(2*tau G.n) :=
        mul_le_mul hNR ht (le_of_lt (tau_pos _)) (by positivity)
      _ = _ := by ring
  have he := buildStoredOuterPartEdges_cost D cert hmst ctx (outerStateEquiv D cert hmst)
  have hcost : (outerPartConstruction D cert hmst ctx).cost =
      edges.cost+(buildDenseComponentPartition edges.val).cost := by
    unfold outerPartConstruction
    exact List.length_append
  rw [hcost,Nat.cast_add]
  change (edges.cost : ℝ)+(buildDenseComponentPartition edges.val).cost ≤ _
  change (edges.cost : ℝ) ≤ _ at he
  have hτ := tau_ge_two G.n
  have hn0 : (0:ℝ) ≤ G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ) ≤ G.m := Nat.cast_nonneg _
  nlinarith

end SSSP.Outer
