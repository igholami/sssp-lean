import SSSP.Local.RuntimeStarConstruction
import SSSP.Local.LocalStarCorrectness

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P)) (ha : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)

 theorem buildRuntimeIncomingStarValues_correct
    (blocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
      (fun v=>partition.stateBlock v=B)) (z : StateVertex P) :
    (buildRuntimeIncomingStarValues P index partition arcs ha blocks).val (index z)=I_star P z :=
  localIncomingStar_eq_of_path_spec P index arcs ha _ _ (localIncomingStarSeeds_nonneg P index)
    (localIncomingStarSeeds_offer P index) (localIncomingStarSeeds_attained P index)
    (buildRuntimeIncomingStarValues_spec P index partition arcs ha blocks) z

 theorem buildRuntimeOutgoingStarValues_correct
    (blocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
      (fun v=>partition.stateBlock v=B)) (z : StateVertex P) :
    (buildRuntimeOutgoingStarValues P index partition arcs ha blocks).val (index z)=O_star P z :=
  localOutgoingStar_eq_of_path_spec P index arcs ha _ _ (localOutgoingStarSeeds_nonneg P index)
    (localOutgoingStarSeeds_offer P index) (localOutgoingStarSeeds_attained P index)
    (buildRuntimeOutgoingStarValues_spec P index partition arcs ha blocks) z

end SSSP.Local
