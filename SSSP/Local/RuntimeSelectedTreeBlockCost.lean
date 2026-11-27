import SSSP.Local.RuntimeSelectedTreeBlockConstruction
import SSSP.Local.RuntimePreparedBlockSizes

/-! Bounds for the actual block MST selections, retained selected-edge lists,
and executed rooted-tree caches. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (StoredArcRecord P))

theorem buildRuntimeSelectedTreeBlock_cost_real {B : Fin partition.size}
    (input : RuntimeTreeBlockInput P index partition arcs B) :
    ((buildRuntimeSelectedTreeBlock P index partition arcs input).cost : ℝ)≤
      2110*((input.graph.m : ℝ)+(input.graph.n : ℝ)*tau input.graph.n) := by
  have hn : 1≤ input.graph.n := by have h := input.root.isLt;omega
  have hc := buildRuntimeSelectedTreeBlock_cost_le P index partition arcs input
  have hM := buildMSTSelection_cost input.graph input.connected hn
  have hcR : ((buildRuntimeSelectedTreeBlock P index partition arcs input).cost : ℝ) ≤
      ((buildMSTSelection input.graph input.connected hn).cost : ℝ)+78*(input.graph.n : ℝ)+3 := by exact_mod_cast hc
  have hnR : (1 : ℝ)≤ input.graph.n := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two input.graph.n) (Nat.cast_nonneg input.graph.n : (0 : ℝ)≤ _)
  nlinarith [(Nat.cast_nonneg input.graph.m : (0 : ℝ)≤ _)]

variable (ha : ∀x y kind,(x,y,kind)∈arcs ↔P.HasArc x y kind)

theorem buildPreparedRuntimeSelectedTreeBlockTable_cost :
    let inputs := prepareRuntimeTreeBlockInputs P index partition arcs ha
    ((buildRuntimeSelectedTreeBlockTable P index partition arcs inputs.val).cost : ℝ) ≤
      2*(partition.size : ℝ)+2110*((arcs.length : ℝ)+(n : ℝ)*tau n) := by
  let inputs := prepareRuntimeTreeBlockInputs P index partition arcs ha
  have hN := prepareRuntimeTreeBlockInputs_sizes_sum P index partition arcs ha
  have hM := prepareRuntimeTreeBlockInputs_edges_sum_le P index partition arcs ha
  change (∑B : Fin partition.size,(inputs.val B).graph.n)=n at hN
  change (∑B : Fin partition.size,(inputs.val B).graph.m)≤ arcs.length at hM
  have hNR : (∑B : Fin partition.size,((inputs.val B).graph.n : ℝ))=(n : ℝ) := by exact_mod_cast hN
  have hMR : (∑B : Fin partition.size,((inputs.val B).graph.m : ℝ))≤(arcs.length : ℝ) := by exact_mod_cast hM
  have hsizes : ∀B : Fin partition.size,(inputs.val B).graph.n≤ n := by
    intro B
    calc
      _ ≤ ∑C : Fin partition.size,(inputs.val C).graph.n :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
      _ = _ := hN
  have hT : (∑B : Fin partition.size,((inputs.val B).graph.n : ℝ)*tau (inputs.val B).graph.n) ≤
      (n : ℝ)*tau n := by
    calc
      _ ≤ ∑B : Fin partition.size,((inputs.val B).graph.n : ℝ)*tau n := by
        apply Finset.sum_le_sum
        intro B _
        exact mul_le_mul_of_nonneg_left (tau_mono (hsizes B)) (Nat.cast_nonneg _)
      _ = _ := by rw [←Finset.sum_mul,hNR]
  have hc := Finset.sum_le_sum
    (fun B (_ : B∈(Finset.univ : Finset (Fin partition.size))) => buildRuntimeSelectedTreeBlock_cost_real P index partition arcs (inputs.val B))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hc
  change ((buildRuntimeSelectedTreeBlockTable P index partition arcs inputs.val).cost : ℝ)≤
    2*(partition.size : ℝ)+2110*((arcs.length : ℝ)+(n : ℝ)*tau n)
  rw [buildRuntimeSelectedTreeBlockTable_cost,←List.ofFn_eq_map,List.sum_ofFn]
  push_cast
  nlinarith
end SSSP.Local
