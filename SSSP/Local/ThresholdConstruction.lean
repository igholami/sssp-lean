import SSSP.Outer.BlockMSTConstruction
import SSSP.Local.LocalArcData
import SSSP.Local.LocalPropagationTables

/-! Local threshold data retains the arrays returned by concrete seed, DAG,
MST-bottleneck and maximum passes. The stored-input adapter accepts actual
state/arc tables; the canonical convenience wrapper uses LocalArcData's current
complete representation specification. -/
set_option autoImplicit false
namespace SSSP.Local
open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local.RadialParams SSSP.Outer
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

noncomputable def computeThresholdDataFromStoredArcs
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {n : ℕ} (index : StateVertex (localRadialParams G T D) ≃ Fin n)
    (block : StateVertex (localRadialParams G T D) → Fin (localRadialParams G T D).numBlocks)
    (hblock : ∀ z, block z = (localRadialParams G T D).blockOf z)
    (physical : Fin n → Fin G.n)
    (hphysical : ∀ i, physical i = (localRadialParams G T D).statePhys (index.symm i))
    (stateBlock : Fin n → Fin (localRadialParams G T D).numBlocks)
    (hstateBlock : ∀ i, stateBlock i = block (index.symm i))
    (arcs : List (RadialArcRecord (localRadialParams G T D)))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ (localRadialParams G T D).HasArc x y k) :
    Comp (ThresholdData G T D) :=
  let P := localRadialParams G T D
  let buckets := buildCertifiedBlockBuckets P
  let trees := buildCertifiedBlockMSTs P
  let tables := buildLocalPropagationTables P index block hblock physical hphysical stateBlock hstateBlock
    arcs harcs trees.val.val trees.val.property
  {val := {
    I0 := tables.val.incoming
    O0 := tables.val.outgoing
    B0 := tables.val.base
    Istar := tables.val.starIncoming
    Ostar := tables.val.starOutgoing
    th := tables.val.threshold
    blockEdgeBuckets := buckets.val.val
    blockEdgeBuckets_eq := buckets.val.property
    blkMST := trees.val.val
    I0_eq := tables.val.incoming_eq
    O0_eq := tables.val.outgoing_eq
    B0_eq := tables.val.base_eq
    Istar_eq := tables.val.starIncoming_eq
    Ostar_eq := tables.val.starOutgoing_eq
    th_eq := tables.val.threshold_eq
    blkMST_isMST := trees.val.property },
    trace := buckets.trace ++ trees.trace ++ tables.trace}

noncomputable def computeThresholdData
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (ThresholdData G T D) :=
  let P := localRadialParams G T D
  let index := localStateEquiv G T D
  computeThresholdDataFromStoredArcs G T D index P.blockOf (fun _ => rfl)
    (fun i => P.statePhys (index.symm i)) (fun _ => rfl)
    (fun i => P.blockOf (index.symm i)) (fun _ => rfl)
    (localArcList G T D) (mem_localArcList_iff G T D)

set_option maxHeartbeats 1000000 in
 theorem computeThresholdData_cost_le
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ((computeThresholdData G T D).cost : ℝ) ≤
      250000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let P := localRadialParams G T D
  let index := localStateEquiv G T D
  have hb := buildIntrastateBuckets_scan_cost_le P
  have hm := buildAllBlockMSTs_cost_le P
  have hpm : (reducedGraph G T).m ≤ G.m := by
    change (reducedEdgeList G T).length ≤ G.m
    simpa only [reducedEdgeList,List.length_finRange] using List.length_filter_le _ (List.finRange G.m)
  have hbR : ((buildCertifiedBlockBuckets P).cost : ℝ) ≤ 192 * (G.m : ℝ) := by
    simp only [buildCertifiedBlockBuckets_cost]
    exact_mod_cast hb.trans (Nat.mul_le_mul_left 192 hpm)
  have hmR : ((buildCertifiedBlockMSTs P).cost : ℝ) ≤
      200000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
    simp only [buildCertifiedBlockMSTs_cost]
    have hpmR : ((reducedGraph G T).m : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hpm
    simp only [reducedGraph_n] at hm
    nlinarith
  have hcard : Fintype.card (StateVertex P) ≤ 4*G.n := P.card_stateVertex_le
  have hblocks : P.numBlocks ≤ 4*G.n := by
    have hh : (∑ _B : Fin P.numBlocks, 1) ≤ ∑ B : Fin P.numBlocks, blockSize P B :=
      Finset.sum_le_sum (fun B _ => blockSize_pos P B)
    have heq := sum_blockSize_eq P
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
    omega
  have harcs := localArcList_length_le G T D
  have ht := tau_ge_two G.n
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hmg : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have htables : ∀ (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST),
      ((buildLocalPropagationTables P index P.blockOf (fun _ => rfl)
        (fun i => P.statePhys (index.symm i)) (fun _ => rfl)
        (fun i => P.blockOf (index.symm i)) (fun _ => rfl)
        (localArcList G T D) (mem_localArcList_iff G T D) trees htrees).cost : ℝ) ≤
      2000*((G.m : ℝ)+(G.n : ℝ)) := by
    intro trees htrees
    have h := buildLocalPropagationTables_cost P index P.blockOf (fun _ => rfl)
      (fun i => P.statePhys (index.symm i)) (fun _ => rfl)
      (fun i => P.blockOf (index.symm i)) (fun _ => rfl)
      (localArcList G T D) (mem_localArcList_iff G T D) trees htrees
    have hnpos := G.n_pos
    have hnat : (buildLocalPropagationTables P index P.blockOf (fun _ => rfl)
        (fun i => P.statePhys (index.symm i)) (fun _ => rfl)
        (fun i => P.blockOf (index.symm i)) (fun _ => rfl)
        (localArcList G T D) (mem_localArcList_iff G T D) trees htrees).cost ≤
      2000*(G.m+G.n) := by
      change _ ≤ 262*Fintype.card (StateVertex P)+42*P.numBlocks+
        130*(localArcList G T D).length+2*G.n+112*(reducedGraph G T).m+10 at h
      omega
    exact_mod_cast hnat
  unfold computeThresholdData computeThresholdDataFromStoredArcs
  simp only [Comp.cost,List.length_append,Nat.cast_add]
  change ((buildCertifiedBlockBuckets P).cost : ℝ) + ((buildCertifiedBlockMSTs P).cost : ℝ) +
    ((buildLocalPropagationTables P index P.blockOf (fun _ => rfl)
      (fun i => P.statePhys (index.symm i)) (fun _ => rfl)
      (fun i => P.blockOf (index.symm i)) (fun _ => rfl)
      (localArcList G T D) (mem_localArcList_iff G T D)
      (buildCertifiedBlockMSTs P).val.val (buildCertifiedBlockMSTs P).val.property).cost : ℝ) ≤ _
  have hprop := htables (buildCertifiedBlockMSTs P).val.val (buildCertifiedBlockMSTs P).val.property
  nlinarith

end SSSP.Local
