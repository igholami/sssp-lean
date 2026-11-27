import SSSP.Local.PreparedRuntimeRadialGraph

/-! Size certificates for returned dense state and block arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} {P : RadialParams G} (input : PreparedRuntimeRadialGraph P)

theorem PreparedRuntimeRadialGraph.packed_size_le : input.packing.arrays.inverse.size≤4*G.n := by
  have he := Fintype.card_congr input.packing.index
  simp only [Fintype.card_fin] at he
  rw [←he]
  exact P.card_stateVertex_le

theorem PreparedRuntimeRadialGraph.blocks_le_packed : input.partition.size≤ input.packing.arrays.inverse.size := by
  have hinj : Function.Injective (fun B => input.packing.index (input.partition.representative B)) := by
    intro B C he
    exact (input.partition.representative_eq B).symm.trans
      ((congrArg input.partition.stateBlock he).trans (input.partition.representative_eq C))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
end SSSP.Local
