import SSSP.Outer.ShortestPaths
import SSSP.Model.TauScaling

/-! Full cost of executed link pruning and hierarchy evaluation. The original
input link count is explicit; arbitrary result objects have no size promise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation

private theorem tau64 (n : ℕ) : tau (64*n)≤8*tau n := by
  have h1 := SSSP.Model.tau_four_mul_le n
  have h2 := SSSP.Model.tau_four_mul_le (4*n)
  have h3 := SSSP.Model.tau_four_mul_le (4*(4*n))
  have eq : 4*(4*(4*n))=64*n := by omega
  rw [eq] at h3
  nlinarith

private theorem tau24 (n : ℕ) : tau (24*n)≤8*tau n :=
  (tau_mono (by omega : 24*n≤64*n)).trans (tau64 n)

 theorem evaluateOuter_cost_withLinks_le {G : PosGraph} (s : Fin G.n) (R : OuterHierarchyResult G) :
    ((evaluateOuter s R).cost : ℝ)≤
      (272640000*(treeQueryOverhead : ℝ)*349+2000243)*((G.m : ℝ)+(G.n : ℝ)*tau G.n)+
        4000*(R.H_out.links.length : ℝ) := by
  have hl := buildPrunedOrderedHierarchy_links_length R.H_out R.c0_eq R.isAnc_root
  have hlR : ((buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val.links.length : ℝ)≤
      2*((R.D_out.M : ℝ)+(R.D_out.N : ℝ)) := by
    have h : ((buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val.links.length : ℝ)≤2*(R.D_out.N : ℝ) := by exact_mod_cast hl
    linarith [Nat.cast_nonneg (α:=ℝ) R.D_out.M]
  have hc0 : (mkOuterSeededStored s R).c0≤2 := by
    change (buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val.c0≤2
    rw [buildPrunedOrderedHierarchy_c0,R.c0_eq]
  have he := evalHierarchy_cost_const (mkOuterSeededStored s R)
    (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root)
    [(R.nativeEntry s,0)] hc0 hlR
  have hc0Eq := mkOuterSeededStored_c0 s R
  have runtime := evaluateHierarchyStoredRuntime_refines (mkOuterSeededStored s R)
    (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) hc0Eq [(R.nativeEntry s,0)]
  have runtimeCost : ((evaluateHierarchyStoredRuntime (mkOuterSeededStored s R)
      (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) hc0Eq [(R.nativeEntry s,0)]).cost : ℝ)≤
      8*((evaluateHierarchy (mkOuterSeededStored s R)
      (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) [(R.nativeEntry s,0)]).cost : ℝ) := by
    exact_mod_cast runtime.cost_le
  have hx := extractRealDist_cost_le R.D_out
    (evaluateHierarchyStoredRuntime (mkOuterSeededStored s R)
      (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) hc0Eq [(R.nativeEntry s,0)]).val.emitted
  have hxR : ((extractRealDist R.D_out
    (evaluateHierarchyStoredRuntime (mkOuterSeededStored s R)
      (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) hc0Eq [(R.nativeEntry s,0)]).val.emitted).cost : ℝ)≤243*(G.n : ℝ) := by
    have hnat : (extractRealDist R.D_out
      (evaluateHierarchyStoredRuntime (mkOuterSeededStored s R)
        (buildPrunedOrderedHierarchy_exactAnc R.H_out R.c0_eq R.isAnc_root) hc0Eq [(R.nativeEntry s,0)]).val.emitted).cost≤243*G.n := by
      have hn := R.N_le
      have positive := G.n_pos
      omega
    exact_mod_cast hnat
  have hnR : (R.D_out.N : ℝ)≤24*(G.n : ℝ) := by exact_mod_cast R.N_le
  have hmR : (R.D_out.M : ℝ)≤96*(G.m : ℝ)+156*(G.n : ℝ) := by exact_mod_cast R.M_le
  have hτR : tau R.D_out.N≤8*tau G.n := (tau_mono R.N_le).trans (tau24 G.n)
  have hprod : (R.D_out.N : ℝ)*tau R.D_out.N≤192*(G.n : ℝ)*tau G.n := by
    have h := mul_le_mul hnR hτR (tau_pos R.D_out.N).le (by positivity)
    nlinarith
  have ht := tau_ge_two G.n
  have hn0 : (0:ℝ)≤G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ)≤G.m := Nat.cast_nonneg _
  have hsize : (R.D_out.M : ℝ)+(R.D_out.N : ℝ)*tau R.D_out.N≤347*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by nlinarith
  have hsk := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg treeQueryOverhead : (0:ℝ)≤_)
  have hn : (1:ℝ)≤G.n := by exact_mod_cast G.n_pos
  have hbase : (G.n : ℝ)≤(G.m : ℝ)+(G.n : ℝ)*tau G.n := by nlinarith
  have hone : (1:ℝ)≤(G.m : ℝ)+(G.n : ℝ)*tau G.n := by linarith
  have honeκ := mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg treeQueryOverhead : (0:ℝ)≤_)
  have hkNat : R.H_out.K+1≤49*G.n := by
    have hk := R.H_out.K_le_two_mul_N
    have hs := R.N_le
    have hp := G.n_pos
    omega
  have hkR : (R.H_out.K : ℝ)+1≤49*(G.n : ℝ) := by exact_mod_cast hkNat
  have hτK : tau (R.H_out.K+1)≤8*tau G.n :=
    (tau_mono (hkNat.trans (by omega))).trans (tau64 G.n)
  have hkp : ((R.H_out.K : ℝ)+1)*tau (R.H_out.K+1)≤392*(G.n : ℝ)*tau G.n := by
    have h := mul_le_mul hkR hτK (tau_pos (R.H_out.K+1)).le (by positivity)
    nlinarith
  have hp := buildPrunedOrderedHierarchy_cost R.H_out R.c0_eq R.isAnc_root
  have hpR : ((buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).cost : ℝ)≤
      2000000*((G.m : ℝ)+(G.n : ℝ)*tau G.n)+4000*(R.H_out.links.length : ℝ) := by nlinarith
  simp only [List.length_cons,List.length_nil,Nat.cast_one,Nat.cast_zero,zero_add] at he
  unfold evaluateOuter
  simp only [Comp.bindWith_cost,Comp.bind_cost',Nat.cast_add]
  unfold mkOuterSeededStored at *
  nlinarith
end SSSP.Outer
