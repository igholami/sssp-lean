import SSSP.Local.StoredLocalTypeIPreludeCost
import SSSP.Local.RuntimePreparationDimensions

/-! The actual type-I caches have linear packed-block multiplicities. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

theorem buildStoredLocalTypeIData_linear_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n) :
    ((buildStoredLocalTypeIData p hmst hlarge).cost : ℝ) ≤ (p.index.size : ℝ)+
      ((1224+128*(Nat.clog 2 (26*L G.n+2)+1)+256*runtimeSeparateSteps G T data : ℕ) : ℝ)*(G.n : ℝ)+
      500*(G.n : ℝ)*tau (4*G.n) := by
  let N := computed.prepared.packing.arrays.inverse.size
  let B := computed.prepared.partition.size
  let C := 181+32*(Nat.clog 2 (26*L G.n+2)+1)+64*runtimeSeparateSteps G T data
  have hc := buildStoredLocalTypeIData_cost p hmst hlarge
  change ((buildStoredLocalTypeIData p hmst hlarge).cost : ℝ) ≤ (p.index.size : ℝ)+
    (C : ℝ)*(B : ℝ)+125*((N : ℝ)+(N : ℝ)*tau N) at hc
  have hn : N ≤ 4*G.n := computed.prepared.packed_size_le
  have hb : B ≤ N := computed.prepared.blocks_le_packed
  have hnR : (N : ℝ) ≤ 4*(G.n : ℝ) := by exact_mod_cast hn
  have hbR : (B : ℝ) ≤ 4*(G.n : ℝ) := by exact_mod_cast hb.trans hn
  have hC := mul_le_mul_of_nonneg_left hbR (Nat.cast_nonneg C : (0 : ℝ) ≤ _)
  have hT : (N : ℝ)*tau N ≤ 4*(G.n : ℝ)*tau (4*G.n) := by
    exact (mul_le_mul_of_nonneg_left (tau_mono hn) (Nat.cast_nonneg N)).trans
      (mul_le_mul_of_nonneg_right hnR (tau_pos _).le)
  dsimp only [C] at hC hc
  push_cast at hC hc ⊢
  nlinarith
end SSSP.Local
