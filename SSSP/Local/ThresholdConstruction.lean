import SSSP.Outer.BlockMSTConstruction

/-! Local threshold-data assembly using actual bucket and block-MST computations.
The semantic bottleneck propagation fields still require traced sweep implementations. -/
set_option autoImplicit false
namespace SSSP.Local
open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local.RadialParams SSSP.Outer
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

noncomputable def computeThresholdData
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (ThresholdData G T D) :=
  let P := localRadialParams G T D
  Comp.bind (buildCertifiedBlockBuckets P) fun buckets =>
    Comp.bind (buildCertifiedBlockMSTs P) fun trees =>
      Comp.bind (Comp.emitN .realCompare (32 * G.m + 48 * G.n) ()) fun _ =>
        Comp.pure
          { I0 := I_0 P
            O0 := O_0 P
            B0 := B_0 P
            Istar := I_star P
            Ostar := O_star P
            th := theta P
            blockEdgeBuckets := buckets.val
            blockEdgeBuckets_eq := buckets.property
            blkMST := trees.val
            I0_eq := rfl
            O0_eq := rfl
            B0_eq := rfl
            Istar_eq := rfl
            Ostar_eq := rfl
            th_eq := rfl
            blkMST_isMST := trees.property }

theorem computeThresholdData_cost_le
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ((computeThresholdData G T D).cost : ℝ) ≤
      250000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let P := localRadialParams G T D
  have hb := buildIntrastateBuckets_scan_cost_le P
  have hm := buildAllBlockMSTs_cost_le P
  have hpm : (reducedGraph G T).m ≤ G.m := by
    change (reducedEdgeList G T).length ≤ G.m
    simpa only [reducedEdgeList, List.length_finRange] using List.length_filter_le _ (List.finRange G.m)
  have hbR : ((buildCertifiedBlockBuckets P).cost : ℝ) ≤ 192 * (G.m : ℝ) := by
    simp only [buildCertifiedBlockBuckets_cost]
    exact_mod_cast hb.trans (Nat.mul_le_mul_left 192 hpm)
  have hmR : ((buildCertifiedBlockMSTs P).cost : ℝ) ≤
      200000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
    simp only [buildCertifiedBlockMSTs_cost]
    have hpmR : ((reducedGraph G T).m : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hpm
    simp only [reducedGraph_n] at hm
    nlinarith
  unfold computeThresholdData
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  change ((buildCertifiedBlockBuckets P).cost : ℝ) +
    (((buildCertifiedBlockMSTs P).cost : ℝ) + _) ≤ _
  have ht := tau_ge_two G.n
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hmg : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  nlinarith

end SSSP.Local
