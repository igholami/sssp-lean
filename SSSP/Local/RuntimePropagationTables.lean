import SSSP.Local.RuntimeBaseThresholds
import SSSP.Local.RuntimeStarCorrectness
import SSSP.Local.RuntimeStarCost
import SSSP.Local.LocalPropagationTables
import SSSP.Local.RuntimeTreeBlockConstruction

/-! All six threshold arrays from runtime state, arc, partition, and MST data. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (physical : Fin n → Fin G.n) (hphysical : ∀i,physical i=P.statePhys (index.symm i))
  (arcs : List (RadialArcRecord P)) (ha : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)
  (forwardBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))
  (reverseBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))

noncomputable def buildRuntimePropagationTables : Comp (LocalPropagationTables P) := by
  let baseRun := buildRuntimeBaseValues P index partition physical hphysical arcs ha
  let incoming := buildRuntimeIncomingStarValues P index partition arcs ha forwardBlocks
  let outgoing := buildRuntimeOutgoingStarValues P index partition arcs ha reverseBlocks
  let threshold := buildCertifiedMaxTable incoming.val outgoing.val
  have hi := buildRuntimeIncomingStarValues_correct P index partition arcs ha forwardBlocks
  have ho := buildRuntimeOutgoingStarValues_correct P index partition arcs ha reverseBlocks
  let output : LocalPropagationTables P := {
    incoming := fun z=>baseRun.val.incoming (index z)
    outgoing := fun z=>baseRun.val.outgoing (index z)
    base := fun z=>baseRun.val.base (index z)
    starIncoming := fun z=>incoming.val (index z)
    starOutgoing := fun z=>outgoing.val (index z)
    threshold := fun z=>threshold.val.val (index z)
    incoming_eq := funext baseRun.val.incoming_eq
    outgoing_eq := funext baseRun.val.outgoing_eq
    base_eq := funext baseRun.val.base_eq
    starIncoming_eq := funext hi
    starOutgoing_eq := funext ho
    threshold_eq := by funext z; rw [threshold.val.property,hi,ho]; rfl
  }
  exact ⟨output,baseRun.trace++incoming.trace++outgoing.trace++threshold.trace⟩

 theorem buildRuntimePropagationTables_cost :
    (buildRuntimePropagationTables P index partition physical hphysical arcs ha forwardBlocks reverseBlocks).cost ≤
      270*n+42*partition.size+130*arcs.length+2*G.n+112*G.m+10 := by
  have hb := buildRuntimeBaseValues_cost P index partition physical hphysical arcs ha
  have hi := buildRuntimeIncomingStarValues_cost P index partition arcs ha forwardBlocks
  have ho := buildRuntimeOutgoingStarValues_cost P index partition arcs ha reverseBlocks
  simp only [buildRuntimePropagationTables,Comp.cost,List.length_append]
  change (buildRuntimeBaseValues P index partition physical hphysical arcs ha).cost+
    (buildRuntimeIncomingStarValues P index partition arcs ha forwardBlocks).cost+
    (buildRuntimeOutgoingStarValues P index partition arcs ha reverseBlocks).cost+
    (buildCertifiedMaxTable _ _).cost≤_
  rw [buildCertifiedMaxTable_cost]
  omega

noncomputable def computeRuntimeThresholds
    (prepareTrees : Comp (∀B,RuntimeTreeBlockInput P index partition arcs B)) : Comp (LocalPropagationTables P) :=
  let trees := buildRuntimeTreeBlockTable P index partition arcs prepareTrees.val
  let values := buildRuntimePropagationTables P index partition physical hphysical arcs ha trees.val
    (fun B=>reverseRuntimeTreeBlock P index partition arcs ha (trees.val B))
  ⟨values.val,prepareTrees.trace++trees.trace++values.trace⟩

end SSSP.Local
