import SSSP.Routing.StoredRouteConstruction
import SSSP.Routing.StoredRoutingDictionaryCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem StoredRoutingDedup.log_bound {G : PivotGraph} (out : StoredRoutingDedup G) :
    Nat.log 2 out.result.1.length+1≤2*uParam G.t := by
  have hu := uParam_ge_one G.t
  by_cases zero : out.result.1.length=0
  · simp only [zero,Nat.log_zero_right]
    omega
  have hlen : out.result.1.length≤G.t*G.t := by rw [out.result_eq];exact (dedupPivotEdges_spec G).2.2.1
  have hpow : G.t+2≤2^uParam G.t := Nat.le_pow_clog (by norm_num) (G.t+2)
  have square : (G.t+2)^2≤(2^uParam G.t)^2 := Nat.pow_le_pow_left hpow 2
  rw [←pow_mul,mul_comm (uParam G.t) 2] at square
  have strict : out.result.1.length<2^(2*uParam G.t) := by nlinarith
  have logarithm := (Nat.log_lt_iff_lt_pow (by norm_num) zero).mpr strict
  omega

 theorem StoredRoutingDedup.record_bound {G : PivotGraph} (out : StoredRoutingDedup G)
    (result : (Fin G.M→ℕ)×List ℝ) (correct : RoutingLoopProperty G out.result.1 result) :
    result.2.length≤3500*G.t*(uParam G.t)^2 := by
  have hlog := out.log_bound
  have hu := uParam_ge_one G.t
  have h1 : (Nat.log 2 out.result.1.length+1)*1120*G.t*uParam G.t≤
      (2*uParam G.t)*1120*G.t*uParam G.t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlog))
  have h2 : (2*uParam G.t)*1120*G.t*uParam G.t=2240*(G.t*(uParam G.t)^2) := by ring
  have h3 : 32*G.t≤32*(G.t*(uParam G.t)^2) :=
    Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_right G.t (by positivity))
  have h4 : 3500*G.t*(uParam G.t)^2=3500*(G.t*(uParam G.t)^2) := by ring
  have hc := correct.1
  omega

 theorem StoredRoutingDedup.loopCost {G : PivotGraph} (out : StoredRoutingDedup G) :
    LVComp.expectedCost (runStoredCertificateLoop G out.result.1.length out.result.1 out.simple)≤
      (28000010*(treeQueryOverhead : ENNReal))*(G.M : ENNReal)+
      (28010000*(treeQueryOverhead : ENNReal))*((G.t : ENNReal)*(uParam G.t : ENNReal)^4) := by
  have h := (runStoredCertificateLoop_spec G out.result.1.length out.result.1 out.simple (le_refl _)).2
  have h1 : (out.result.1.length : ENNReal)≤(G.M : ENNReal) := by
    have hl : out.result.1.length≤G.M := by rw [out.result_eq];exact (dedupPivotEdges_spec G).2.1
    exact_mod_cast hl
  have h2 : ((Nat.log 2 out.result.1.length+1 : ℕ) : ENNReal)≤2*(uParam G.t : ENNReal) := by exact_mod_cast out.log_bound
  calc
    _ ≤ (28000010*(treeQueryOverhead : ENNReal))*(out.result.1.length : ENNReal)+
        (14005000*(treeQueryOverhead : ENNReal))*(((Nat.log 2 out.result.1.length+1 : ℕ) : ENNReal)*
          (G.t : ENNReal)*(uParam G.t : ENNReal)^3) := h
    _ ≤ (28000010*(treeQueryOverhead : ENNReal))*(G.M : ENNReal)+
        (14005000*(treeQueryOverhead : ENNReal))*((2*(uParam G.t : ENNReal))*
          (G.t : ENNReal)*(uParam G.t : ENNReal)^3) := by gcongr
    _ = _ := by ring

 theorem nameConstructedRoutes_correct (G : PivotGraph) :
    LVComp.AlwaysCorrect (nameConstructedRoutes G) (fun cert =>
      cert.P=certP G ∧cert.dict.length≤3500*G.t*(uParam G.t)^2 ∧
      cert.P≤16*256*(4*(uParam G.t : ℝ)+3)*(uParam G.t : ℝ)^2) := by
  unfold nameConstructedRoutes
  split_ifs with empty
  · apply LVComp.ofComp_alwaysCorrect
    simp only [buildStoredEmptyRouteCertificate_P,buildStoredEmptyRouteCertificate_dict,List.length_nil]
    exact ⟨trivial,Nat.zero_le _,certP_le_bound G⟩
  · refine LVComp.seq_alwaysCorrect _ _ (fun _=>True) _ (LVComp.ofComp_alwaysCorrect _ _ trivial) ?_
    intro frame hf
    refine LVComp.seqWith_alwaysCorrect _ _ _ ?_
    intro outcome supported
    apply LVComp.ofComp_alwaysCorrect
    simp only [buildStoredRoutePostprocessing_P,buildStoredRoutePostprocessing_dict]
    exact ⟨trivial,(buildDictionary_spec outcome.val.2).2.1.trans
      (frame.record_bound outcome.val (frame.loopCorrect outcome supported)),certP_le_bound G⟩
end SSSP.Routing
