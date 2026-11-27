import SSSP.Local.RuntimeLocalForestLinearCost

/-! The complete executed general local forest has the paper's local work rate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildRuntimeLocalForestPipeline buildStoredLocalNamedSupports

theorem buildRuntimeLocalForestPipeline_cost_sharp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    ((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)≤
      42000*(G.m : ℝ)+1100000*(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))) := by
  let owners := (buildStoredLocalNamedSupports G T).val.radial.owners
  let c := Nat.clog 2 (L G.n+2)
  let S := runtimeSeparateSteps G T owners
  let q := Nat.clog 2 (26*L G.n+2)+1
  let b := Nat.clog 2 (localB G.n+2)
  let s := Nat.clog 2 (S+3)+1
  let k := localLogK (localB G.n)
  let ll := 1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))
  have hc := buildRuntimeLocalForestPipeline_linear_cost G T hmst hlarge
  change ((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)≤
    (40*(k : ℝ)+823000+416*(q : ℝ)+258*(S : ℝ)+24*(b : ℝ)+128*(s : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162780*(G.n : ℝ)*tau G.n+12 at hc
  have hk : k≤5+4*c := by have h := localLogK_le_clog_L G.n;dsimp only [k,c];omega
  have hq : q≤6+c := clog_narrow_local_le G.n
  have hb : b≤1+4*c := by have h := clog_localB_le G;dsimp only [b,c];omega
  have hS : S≤15+12*c := by
    have h := runtimeSeparateSteps_le G T owners
    change S≤12+3*b at h
    omega
  have hs : s≤19+12*c := by
    have h := clog_two_le_self (S+3)
    dsimp only [s]
    omega
  have hkR : (k : ℝ)≤5+4*(c : ℝ) := by exact_mod_cast hk
  have hqR : (q : ℝ)≤6+(c : ℝ) := by exact_mod_cast hq
  have hbR : (b : ℝ)≤1+4*(c : ℝ) := by exact_mod_cast hb
  have hSR : (S : ℝ)≤15+12*(c : ℝ) := by exact_mod_cast hS
  have hsR : (s : ℝ)≤19+12*(c : ℝ) := by exact_mod_cast hs
  have hcoeff : 40*(k : ℝ)+823000+416*(q : ℝ)+258*(S : ℝ)+24*(b : ℝ)+128*(s : ℝ)≤
      835000+5500*(c : ℝ) := by nlinarith only [hkR,hqR,hbR,hSR,hsR,(Nat.cast_nonneg c : (0 : ℝ)≤ _)]
  have hn0 : (0 : ℝ)≤G.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ)≤G.n := by exact_mod_cast G.n_pos
  have hcoeffN := mul_le_mul_of_nonneg_right hcoeff hn0
  have hclog := mul_le_mul_of_nonneg_left (clog_L_le_four_loglog G.n) hn0
  have htau := mul_le_mul_of_nonneg_left (tau_le_four_loglog G.n) hn0
  have hll := mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) hn0
  have hm : (reducedGraph G T).m≤G.m := by
    change (reducedEdgeList G T).length≤G.m
    calc (reducedEdgeList G T).length≤(List.finRange G.m).length := List.length_filter_le _ _
         _ = G.m := List.length_finRange
  have hmR : ((reducedGraph G T).m : ℝ)≤(G.m : ℝ) := by exact_mod_cast hm
  dsimp only [c,ll] at hcoeffN ⊢
  generalize hpCost : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost = pipelineCost at hc ⊢
  nlinarith only [hc,hcoeffN,hclog,htau,hll,hmR,hn1,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _)]
theorem buildRuntimeLocalForestPipeline_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    ((buildRuntimeLocalForestPipeline G T hmst hlarge).cost : ℝ)≤
      1400000*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) := by
  have hc := buildRuntimeLocalForestPipeline_cost_sharp G T hmst hlarge
  have hll := one_add_loglog_ge_two G.n
  generalize hcost : (buildRuntimeLocalForestPipeline G T hmst hlarge).cost = cost at hc ⊢
  nlinarith only [hc,hll,(Nat.cast_nonneg G.m : (0 : ℝ)≤ _),(Nat.cast_nonneg G.n : (0 : ℝ)≤ _)]
end SSSP.Local
