import SSSP.Local.StoredLocalNamedSupportCost
import SSSP.Local.StoredLocalNamedSupportSizes
import SSSP.Local.RuntimeTypeILinearCost

/-! Cost of the complete executed named-support and type-I source. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildStoredLocalNamedSupports buildStoredLocalTypeIData

theorem buildStoredLocalTypeIPrelude_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    let owners := (buildStoredLocalNamedSupports G T).val.radial.owners
    ((buildStoredLocalTypeIPrelude G T hmst hlarge).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+303226+
        128*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        256*(runtimeSeparateSteps G T owners : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162000*(G.n : ℝ)*tau G.n+12 := by
  let source := buildStoredLocalNamedSupports G T
  have hs := buildStoredLocalNamedSupports_cost G T hlarge
  have hd := buildStoredLocalTypeIData_linear_cost source.val.supportData hmst hlarge
  have hk := (buildStoredLocalNamedSupports_sizes G T hlarge).1
  change source.val.supportData.index.size≤2*G.n at hk
  have hkR : (source.val.supportData.index.size : ℝ)≤2*(G.n : ℝ) := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_left (tau_four_mul_le G.n) (Nat.cast_nonneg G.n : (0 : ℝ)≤ _)
  have hc : ((buildStoredLocalTypeIPrelude G T hmst hlarge).cost : ℝ)=
      (source.cost : ℝ)+((buildStoredLocalTypeIData source.val.supportData hmst hlarge).cost : ℝ) := by
    simp only [buildStoredLocalTypeIPrelude,Comp.bind_cost',Comp.pure_cost,Nat.add_zero,Nat.cast_add]
    rfl
  rw [hc]
  dsimp only [source] at hd hkR ⊢
  push_cast at hd ⊢
  nlinarith
end SSSP.Local
