import SSSP.Routing.StoredRoutingBounds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem storedRouteOverhead (x : ENNReal) : x≤(treeQueryOverhead : ENNReal)*x := by
  have h : (1:ENNReal)≤(treeQueryOverhead : ENNReal) := by exact_mod_cast treeQueryOverhead_pos
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h zero_le

 theorem nameConstructedRoutes_expectedCost_sharp (G : PivotGraph) :
    LVComp.expectedCost (nameConstructedRoutes G)≤
      (50000000*(treeQueryOverhead : ENNReal))*
        ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) := by
  by_cases empty : G.M=0
  · rw [nameConstructedRoutes,dif_pos empty,LVComp.ofComp_expectedCost,buildStoredEmptyRouteCertificate_cost]
    have hn : (buildStoredRoutingStretch G).cost≤800*(G.t*(uParam G.t)^4+1) := by
      have bound:=buildStoredRoutingStretch_cost G
      by_cases zero : G.t=0
      · simpa [zero,uParam] using bound.trans (by norm_num [zero,uParam] :
          400*(G.t+1)*(uParam G.t)^4≤800*(G.t*(uParam G.t)^4+1))
      · have positive : 1≤G.t :=Nat.one_le_iff_ne_zero.mpr zero
        have mulBound:=Nat.mul_le_mul_right ((uParam G.t)^4) (show G.t+1≤2*G.t by omega)
        nlinarith
    have hs : ((buildStoredRoutingStretch G).cost : ENNReal)≤
        800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) :=by exact_mod_cast hn
    calc
      _ ≤800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) := hs
      _ ≤50000000*((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) :=by
        rw [empty,Nat.cast_zero,zero_add]
        gcongr
        norm_num
      _ ≤(treeQueryOverhead : ENNReal)*(50000000*
          ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1)) :=storedRouteOverhead _
      _ = _ :=by ring
  let work : ENNReal := (G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4
  have positive : 1≤G.t := by
    have hm : 0<G.M := Nat.pos_of_ne_zero empty
    have ht := (G.u ⟨0,hm⟩).isLt
    omega
  have hu : (G.t : ENNReal)≤(G.t : ENNReal)*(uParam G.t : ENNReal)^4 := by
    have h : (1:ENNReal)≤(uParam G.t : ENNReal)^4 := by
      exact_mod_cast (one_le_pow₀ (uParam_ge_one G.t) : 1≤(uParam G.t)^4)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show (0:ENNReal)≤(G.t : ENNReal) from zero_le)
  have hdedup : LVComp.expectedCost (LVComp.ofComp (buildStoredRoutingDedup G))≤
      (1000*(treeQueryOverhead : ENNReal))*work := by
    rw [LVComp.ofComp_expectedCost]
    have hnat := (dedupPivotEdges_spec G).2.2.2.2
    have h : ((buildStoredRoutingDedup G).cost : ENNReal)≤18*(G.M : ENNReal)+14*(G.t : ENNReal) := by exact_mod_cast hnat
    calc
      _ ≤ 18*(G.M : ENNReal)+14*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) :=
        h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hu zero_le))
      _ ≤ 1000*work := by dsimp [work];rw [mul_add];gcongr <;>norm_num
      _ ≤ (treeQueryOverhead : ENNReal)*(1000*work) := storedRouteOverhead _
      _ = _ := by ring
  have tail : ∀frame : StoredRoutingDedup G,
      LVComp.expectedCost
        (LVComp.seqWith (runStoredCertificateLoop G frame.result.1.length frame.result.1 frame.simple)
          fun outcome supported =>LVComp.ofComp (buildStoredRoutePostprocessing G frame.result.2 outcome.val
            (frame.finalValidity outcome.val (frame.loopCorrect outcome supported))))≤
      (31000000*(treeQueryOverhead : ENNReal))*work := by
    intro frame
    have loopBound : LVComp.expectedCost (runStoredCertificateLoop G frame.result.1.length frame.result.1 frame.simple)≤
        (30000000*(treeQueryOverhead : ENNReal))*work := by
      have h := frame.loopCost
      calc
        _ ≤ (28000010*(treeQueryOverhead : ENNReal))*(G.M : ENNReal)+
            (28010000*(treeQueryOverhead : ENNReal))*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) := h
        _ ≤ (30000000*(treeQueryOverhead : ENNReal))*(G.M : ENNReal)+
            (30000000*(treeQueryOverhead : ENNReal))*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) := by gcongr <;>norm_num
        _ = _ := by dsimp [work];ring
    have postBound : ∀outcome supported,
        LVComp.expectedCost (LVComp.ofComp (buildStoredRoutePostprocessing G frame.result.2 outcome.val
          (frame.finalValidity outcome.val (frame.loopCorrect outcome supported))))≤
        (1000000*(treeQueryOverhead : ENNReal))*work := by
      intro outcome supported
      rw [LVComp.ofComp_expectedCost,buildStoredRoutePostprocessing_cost]
      push_cast
      have stretchR : ((buildStoredRoutingStretch G).cost : ENNReal)≤
          800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) := by
        have bound := buildStoredRoutingStretch_cost G
        have counted : (buildStoredRoutingStretch G).cost≤800*(G.t*(uParam G.t)^4) :=by
          have sizeBound : G.t+1≤2*G.t :=by omega
          have multiplied:=Nat.mul_le_mul_right ((uParam G.t)^4) sizeBound
          nlinarith
        exact_mod_cast counted
      have dictionary := routingDictionary_cost_le G outcome.val.2 positive
        (frame.record_bound outcome.val (frame.loopCorrect outcome supported))
      have dictionaryR : ((buildDictionary outcome.val.2).cost : ENNReal)≤
          200000*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) := by exact_mod_cast dictionary
      calc
        _ ≤800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4)+
            200000*((G.t : ENNReal)*(uParam G.t : ENNReal)^4)+5*(G.M : ENNReal) :=
          add_le_add (add_le_add stretchR dictionaryR) (le_refl _)
        _ =200800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4)+5*(G.M : ENNReal) := by ring
        _ ≤ 1000000*work := by
          dsimp [work]
          rw [mul_add,add_comm (200800*((G.t : ENNReal)*(uParam G.t : ENNReal)^4))]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (by norm_num : (5:ENNReal)≤1000000) zero_le)
            (mul_le_mul_of_nonneg_right (by norm_num : (200800:ENNReal)≤1000000) zero_le)
        _ ≤ (treeQueryOverhead : ENNReal)*(1000000*work) := storedRouteOverhead _
        _ = _ := by ring
    have h := LVComp.seqWith_expectedCost_le _ _ _ _ loopBound postBound
    convert h using 1 <;>ring
  rw [nameConstructedRoutes,dif_neg empty]
  have h := LVComp.seq_expectedCost_le _ _ (fun _=>True)
    ((1000*(treeQueryOverhead : ENNReal))*work) ((31000000*(treeQueryOverhead : ENNReal))*work)
    (LVComp.ofComp_alwaysCorrect _ _ trivial) hdedup (fun frame _=>tail frame)
  refine h.trans ?_
  change _≤(50000000*(treeQueryOverhead : ENNReal))*(work+1)
  calc
    _ = (31001000*(treeQueryOverhead : ENNReal))*work := by ring
    _ ≤ (50000000*(treeQueryOverhead : ENNReal))*work :=by gcongr <;>norm_num
    _ ≤ _ :=by gcongr;exact le_add_of_nonneg_right zero_le

theorem nameConstructedRoutes_expectedCost_le (G : PivotGraph) :
    LVComp.expectedCost (nameConstructedRoutes G)≤
      (100000000*(treeQueryOverhead : ENNReal))*
        ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) :=by
  exact (nameConstructedRoutes_expectedCost_sharp G).trans (by gcongr <;>norm_num)

theorem nameConstructedRoutes_expectedCost_nonempty (G : PivotGraph) (positive : 1≤G.t) :
    LVComp.expectedCost (nameConstructedRoutes G)≤
      (100000000*(treeQueryOverhead : ENNReal))*
        ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4) :=by
  have one : (1:ENNReal)≤(G.t : ENNReal)*(uParam G.t : ENNReal)^4 :=by
    have hu : 1≤(uParam G.t)^4 :=one_le_pow₀ (uParam_ge_one G.t)
    exact_mod_cast (show 1≤G.t*(uParam G.t)^4 by nlinarith)
  have workOne : (1:ENNReal)≤(G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4 :=
    one.trans (le_add_of_nonneg_left zero_le)
  calc
    _ ≤ _ :=nameConstructedRoutes_expectedCost_sharp G
    _ ≤ (50000000*(treeQueryOverhead : ENNReal))*(2*((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4)) :=by
      gcongr
      simpa only [two_mul,add_comm] using add_le_add_right workOne ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4)
    _ = _ :=by ring

theorem nameConstructedRoutes_expectedCost_linear (G : PivotGraph) (N : ℕ)
    (hN : (L N) ^ 64 < N) (ht : G.t ≤ 2 * (1 + N / (L N) ^ 64)) :
    LVComp.expectedCost (nameConstructedRoutes G) ≤ (400000000 * (treeQueryOverhead : ENNReal)) * ((G.M : ENNReal) + (N : ENNReal)) := by
  have hspec := nameConstructedRoutes_expectedCost_sharp G
  have hLpos : 1 ≤ L N := L_ge_one N
  have ht_le_N : G.t ≤ 4 * N := by
    have hdiv : N / (L N) ^ 64 ≤ N := Nat.div_le_self N _
    have hNpos : 1 ≤ N := by
      have : 1 ≤ (L N) ^ 64 := one_le_pow₀ hLpos
      omega
    omega
  have hu_le : uParam G.t ≤ 3 * L N := by
    unfold uParam L
    have hpow : N + 2 ≤ 2 ^ Nat.clog 2 (N + 2) := Nat.le_pow_clog (by norm_num) (N + 2)
    have h1 : G.t + 2 ≤ 2 ^ (3 * Nat.clog 2 (N + 2)) := by
      have h4 : 4 * (N + 2) ≤ 4 * 2 ^ Nat.clog 2 (N + 2) := Nat.mul_le_mul_left 4 hpow
      have h2_2 : 4 * 2 ^ Nat.clog 2 (N + 2) = 2 ^ (Nat.clog 2 (N + 2) + 2) := by
        rw [pow_add]; norm_num; ring
      have hc1 : 1 ≤ Nat.clog 2 (N + 2) := L_ge_one N
      have hle : 2 ^ (Nat.clog 2 (N + 2) + 2) ≤ 2 ^ (3 * Nat.clog 2 (N + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.clog_le_of_le_pow h1
  have hpoly : G.t * (uParam G.t) ^ 4 ≤ 4 * N := by
    have hL4 : (uParam G.t) ^ 4 ≤ 81 * (L N) ^ 4 := by
      calc (uParam G.t) ^ 4 ≤ (3 * L N) ^ 4 := Nat.pow_le_pow_left hu_le 4
        _ = 81 * (L N) ^ 4 := by ring
    have h81_le : 81 * (L N) ^ 4 ≤ (L N) ^ 10 := by
      have hN_ge2 : 2 ≤ N := by
        by_contra hlt; push Not at hlt
        have : N ≤ 1 := by omega
        have h1 : 1 ≤ (L N) ^ 64 := one_le_pow₀ hLpos
        omega
      have hL_ge2 : 2 ≤ L N := L_ge_two N (by omega)
      have hN_gt : 2 ^ 64 < N := lt_of_le_of_lt (Nat.pow_le_pow_left hL_ge2 64) hN
      have hL_ge64 : 64 ≤ L N := by
        unfold L
        have hlt : 2 ^ 63 < N + 2 := by
          have : 2 ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
          omega
        have := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
        omega
      calc 81 * (L N) ^ 4 ≤ (L N) ^ 2 * (L N) ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (L N) ^ 6 := by ring
        _ ≤ (L N) ^ 10 := Nat.pow_le_pow_right hLpos (by norm_num)
    have hpiv := pivot_polylog_le_linear N hN
    calc G.t * (uParam G.t) ^ 4
        ≤ (2 * (1 + N / (L N) ^ 64)) * (L N) ^ 10 := Nat.mul_le_mul ht (hL4.trans h81_le)
      _ = 2 * ((1 + N / (L N) ^ 64) * (L N) ^ 10) := by ring
      _ ≤ 2 * (2 * N) := Nat.mul_le_mul_left 2 hpiv
      _ = 4 * N := by ring
  have hpoly_enn : (G.t : ENNReal) * (uParam G.t : ENNReal) ^ 4 ≤ 4 * (N : ENNReal) := by
    exact_mod_cast hpoly
  have positiveN : 1≤N :=by
    have : 1≤(L N)^64 :=one_le_pow₀ hLpos
    omega
  have oneN : (1:ENNReal)≤(N:ENNReal) :=by exact_mod_cast positiveN
  calc LVComp.expectedCost (nameConstructedRoutes G)
      ≤ (50000000*(treeQueryOverhead : ENNReal))*
          ((G.M : ENNReal)+(G.t : ENNReal)*(uParam G.t : ENNReal)^4+1) :=hspec
    _ ≤ (50000000*(treeQueryOverhead : ENNReal))*((G.M : ENNReal)+4*(N:ENNReal)+(N:ENNReal)) :=by
      gcongr
    _ = (50000000*(treeQueryOverhead : ENNReal))*(G.M:ENNReal)+
        (250000000*(treeQueryOverhead : ENNReal))*(N:ENNReal) :=by ring
    _ ≤ (400000000*(treeQueryOverhead : ENNReal))*(G.M:ENNReal)+
        (400000000*(treeQueryOverhead : ENNReal))*(N:ENNReal) :=by gcongr <;>norm_num
    _ = _ :=by ring

end SSSP.Routing
