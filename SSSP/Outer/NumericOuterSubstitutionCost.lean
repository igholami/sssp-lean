import SSSP.Local.Substitution
import SSSP.Model.Asymptotics

/-! The paper's small-atom substitution bound on the actual outer graph's
physical input sizes. The hypotheses are structural sizes, not operation costs. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation
attribute [local irreducible] substituteAtoms

private theorem numericOuterSubstitution_scalar (G : PosGraph) (states arcs : ℕ) (cost : ℝ)
    (hstates : states≤6*G.n) (harcs : arcs≤8*G.m+9*G.n)
    (hc : cost≤C_sub*((arcs : ℝ)+(states : ℝ)*(1+Real.logb 2 (Real.logb 2 ((((L G.n)^64 : ℕ) : ℝ)+4))))) :
    cost≤120*C_sub*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  have hC : (0:ℝ)≤C_sub :=by unfold C_sub C_loc;norm_num
  have hs : (states : ℝ)≤6*(G.n : ℝ) :=by exact_mod_cast hstates
  have hm : (arcs : ℝ)≤8*(G.m : ℝ)+9*(G.n : ℝ) :=by exact_mod_cast harcs
  have hl : 1+Real.logb 2 (Real.logb 2 (((L G.n)^64 : ℕ)+4 : ℝ))≤10*tau G.n :=by
    push_cast
    exact log_log_L64_le_tau G.n
  have hlpos : (0:ℝ)≤1+Real.logb 2 (Real.logb 2 (((L G.n)^64 : ℕ)+4 : ℝ)) :=by
    have hh :=one_add_loglog_ge_two ((L G.n)^64)
    linarith only [hh]
  have hprod :=mul_le_mul hs hl hlpos (show (0:ℝ)≤6*(G.n : ℝ) by positivity)
  have hmain :=mul_le_mul_of_nonneg_left (add_le_add hm hprod) hC
  have ht :=mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤G.m :=Nat.cast_nonneg _
  have hn0 : (0:ℝ)≤G.n :=Nat.cast_nonneg _
  have htn0 : (0:ℝ)≤(G.n : ℝ)*tau G.n :=mul_nonneg hn0 (tau_pos G.n).le
  have hpoly : 8*(G.m : ℝ)+9*(G.n : ℝ)+(6*(G.n : ℝ))*(10*tau G.n)≤
      120*((G.m : ℝ)+(G.n : ℝ)*tau G.n) :=by nlinarith only [ht,hm0,htn0]
  have hfinal :=mul_le_mul_of_nonneg_left hpoly hC
  calc
    _≤C_sub*(8*(G.m : ℝ)+9*(G.n : ℝ)+(6*(G.n : ℝ))*(10*tau G.n)) :=hc.trans hmain
    _≤C_sub*(120*((G.m : ℝ)+(G.n : ℝ)*tau G.n)) :=hfinal
    _=120*C_sub*((G.m : ℝ)+(G.n : ℝ)*tau G.n) :=by ring

theorem numericOuterSubstitution_cost_physical (G : PosGraph)
    (graph : StateGraph G.toMultigraph) (PH : PartitionHierarchy graph)
    (hstates : graph.N≤6*G.n) (harcs : graph.M≤8*G.m+9*G.n)
    (hatoms : ∀p hp,(PH.atom p hp).graph.n<(L G.n)^64) :
    ((substituteAtoms PH).cost : ℝ)≤120*C_sub*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  exact numericOuterSubstitution_scalar G graph.N graph.M ((substituteAtoms PH).cost : ℝ) hstates harcs
    (substituteAtoms_cost_le PH (Nat.one_le_pow _ _ (L_ge_one G.n)) hatoms)
end SSSP.Outer
