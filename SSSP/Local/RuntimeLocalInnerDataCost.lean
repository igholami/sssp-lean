import SSSP.Local.RuntimeLocalInnerPipeline
import SSSP.Local.RuntimeLocalWorkBounds
import SSSP.Local.RuntimePreparationDimensions

/-! Linear packed-state bound for the executed tiny/middle reconstruction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
attribute [local irreducible] buildRuntimeLocalInnerData

theorem buildRuntimeLocalInnerData_linear_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (prelude : StoredLocalTypeIData p) (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (presence : RuntimeMiddleGridPresence prelude) :
    ((buildRuntimeLocalInnerData p prelude hlarge presence).cost : ℝ)≤
      (7920+24*(Nat.clog 2 (localB G.n+2) : ℝ)+
        128*((Nat.clog 2 (runtimeSeparateSteps G T data+3)+1 : ℕ) : ℝ)+
        2*(runtimeSeparateSteps G T data : ℝ))*(G.n : ℝ)+480*(G.n : ℝ)*tau G.n := by
  let N := computed.prepared.packing.arrays.inverse.size
  let B := computed.prepared.partition.size
  let S := runtimeSeparateSteps G T data
  let b := Nat.clog 2 (localB G.n+2)
  let s := Nat.clog 2 (S+3)+1
  have hi := buildRuntimeLocalInnerData_cost p prelude hmst hlarge presence
  have hiR : ((buildRuntimeLocalInnerData p prelude hlarge presence).cost : ℝ)≤12*(B : ℝ)+
      ((1966+6*b+32*s : ℕ) : ℝ)*(N : ℝ)+6*(N : ℝ)*(ufB1 N : ℝ)+2*(S : ℝ)+8 := by exact_mod_cast hi
  have hN : N≤4*G.n := computed.prepared.packed_size_le
  have hB : B≤N := computed.prepared.blocks_le_packed
  have hNR : (N : ℝ)≤4*(G.n : ℝ) := by exact_mod_cast hN
  have hBR : (B : ℝ)≤(N : ℝ) := by exact_mod_cast hB
  have hn : (1 : ℝ)≤G.n := by exact_mod_cast G.n_pos
  have hu : (ufB1 N : ℝ)≤20*tau G.n := by
    have h := ufB1_le_ten_tau N
    have ht := (tau_mono hN).trans (tau_four_mul_le G.n)
    linarith
  have hNU : (N : ℝ)*(ufB1 N : ℝ)≤80*(G.n : ℝ)*tau G.n := by
    have h1 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N : (0 : ℝ)≤ _)
    have h2 := mul_le_mul_of_nonneg_right hNR (show (0 : ℝ)≤20*tau G.n from by have h := tau_pos G.n;positivity)
    nlinarith
  have hcoef := mul_le_mul_of_nonneg_left hNR (Nat.cast_nonneg (1966+6*b+32*s) : (0 : ℝ)≤ _)
  have hS := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg S : (0 : ℝ)≤ _)
  dsimp only [S,s,b] at hiR hcoef hS
  push_cast at hiR hcoef ⊢
  nlinarith
end SSSP.Local
