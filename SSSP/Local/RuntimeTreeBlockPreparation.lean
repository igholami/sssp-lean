import SSSP.Local.RuntimeTreeBlockGraphTable
import SSSP.Local.RuntimeGraphCertification

/-! Complete preparation of runtime block inputs from retained state/arc data.
The member/inverse arrays and all block endpoint, weight and adjacency arrays
are computed before proof-only connectivity certificates are attached. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

noncomputable def prepareRuntimeTreeBlockInputs :
    Comp (∀B,RuntimeTreeBlockInput P index partition arcs B) :=
  let members := buildRuntimeMemberData partition.stateBlock
  let graphs := buildRuntimeStoredBlockGraphTable P index partition members.val arcs ha
  { val := fun B => certifyRuntimeBlockInput P index partition members.val arcs ha B (graphs.val B)
    trace := members.trace++graphs.trace }

theorem prepareRuntimeTreeBlockInputs_cost :
    (prepareRuntimeTreeBlockInputs P index partition arcs ha).cost ≤ 8*n+9*partition.size+27*arcs.length := by
  have hm := buildRuntimeMemberData_cost partition.stateBlock
  have hg := buildRuntimeStoredBlockGraphTable_cost P index partition
    (buildRuntimeMemberData partition.stateBlock).val arcs ha
  unfold prepareRuntimeTreeBlockInputs
  simp only [Comp.cost,List.length_append]
  change (buildRuntimeMemberData partition.stateBlock).cost+
    (buildRuntimeStoredBlockGraphTable P index partition (buildRuntimeMemberData partition.stateBlock).val arcs ha).cost ≤ _
  omega

end SSSP.Local
