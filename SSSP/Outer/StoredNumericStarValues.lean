import SSSP.Outer.StoredIncomingStarCorrectness
import SSSP.Outer.StoredOutgoingStarCorrectness
import SSSP.Outer.StoredReverseBlockTree
import SSSP.Outer.OuterStarValues

/-! Retain numeric incoming/outgoing/threshold arrays produced by the two
implemented sweeps and the implemented pointwise maximum pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

structure StoredNumericStarValues (data : StoredAugmentedStatePacking D cert hmst ordinary) where
  incoming : Fin data.size → WithTop ℝ
  outgoing : Fin data.size → WithTop ℝ
  threshold : Fin data.size → WithTop ℝ
  incoming_eq : ∀z,incoming (data.index z)=augI_star D cert hmst z
  outgoing_eq : ∀z,outgoing (data.index z)=augO_star D cert hmst z
  threshold_eq : ∀z,threshold (data.index z)=augTheta D cert hmst z

variable (radial : StoredOuterRadialGraph data) (input : StoredOuterSeedInput D cert hmst)
  (partition : StoredAugmentedBlockPartition data)
  (trees : ∀B,EmbeddedBlockTree (storedMacroFreeWeightedGraph radial.state.network)
    (fun v =>partition.stateBlock v=B))

noncomputable def buildStoredNumericStarValues : Comp (StoredNumericStarValues data) :=
  let incoming := buildStoredIncomingStarSweep radial input partition trees
  let outgoing := buildStoredOutgoingStarSweep radial input partition
    (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))
  let maxima := certifiedMaxTable incoming.val outgoing.val
  ⟨{
    incoming := incoming.val
    outgoing := outgoing.val
    threshold := maxima.val.val
    incoming_eq := buildStoredIncomingStarSweep_eq radial input partition trees
    outgoing_eq := buildStoredOutgoingStarSweep_eq radial input partition
      (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))
    threshold_eq := by
      intro z
      exact (maxima.val.property _).trans (congrArg₂ max
        (buildStoredIncomingStarSweep_eq radial input partition trees z)
        (buildStoredOutgoingStarSweep_eq radial input partition
          (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B)) z)) },
    incoming.trace++outgoing.trace++maxima.trace⟩

theorem buildStoredNumericStarValues_cost :
    (buildStoredNumericStarValues radial input partition trees).cost=
      (buildStoredIncomingStarSweep radial input partition trees).cost+
      (buildStoredOutgoingStarSweep radial input partition
        (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))).cost+7*data.size := by
  unfold buildStoredNumericStarValues
  simp only [Comp.cost,List.length_append,←Nat.add_assoc]
  have hm := certifiedMaxTable_cost
    (buildStoredIncomingStarSweep radial input partition trees).val
    (buildStoredOutgoingStarSweep radial input partition
      (fun B =>storedReverseEmbeddedBlockTree radial.state.network (trees B))).val
  simp only [Comp.cost] at hm
  rw [hm]
  simp only [StoredAugmentedStatePacking.size,Nat.add_assoc]

def StoredNumericStarValues.view (values : StoredNumericStarValues data) : OuterStarValues D cert hmst where
  incoming := fun z =>values.incoming (data.index z)
  outgoing := fun z =>values.outgoing (data.index z)
  threshold := fun z =>values.threshold (data.index z)
  incoming_eq := funext values.incoming_eq
  outgoing_eq := funext values.outgoing_eq
  threshold_eq := funext values.threshold_eq
end SSSP.Outer
