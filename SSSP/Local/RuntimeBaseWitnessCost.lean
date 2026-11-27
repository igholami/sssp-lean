import SSSP.Local.RuntimeBaseWitnesses

/-! Linear recorded work for the full B₀ provenance pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

theorem buildRuntimeBaseWitnesses_cost (tables : StoredRadialTables P)
    (input : PreparedRuntimeRadialGraph P) :
    (buildRuntimeBaseWitnesses P tables input).cost ≤ 10*G.n+98*G.m+
      20*input.partition.size+49*input.packing.arrays.inverse.size+52*input.arcs.length+5 := by
  let native:=buildRuntimeNativeEntries P input.packing
  let nativeBlock:=buildStoredPullback native.val.val input.partition.stateBlock
  let forward:=buildRuntimeQuotient P input.packing.index input.partition input.arcs
  let inSeeds:=buildWitnessMacroSeeds tables.macroFlag G.u G.v nativeBlock.val.val G.w
  let incoming:=propagateWitnessDAGMin forward.val
    (runtimeQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) inSeeds.val
  let physicalSeeds:=buildWitnessMacroSeeds tables.macroFlag G.u G.v (fun v =>v) G.w
  let stateSeeds:=buildStoredPullback input.physical physicalSeeds.val
  let outSeeds:=buildWitnessIndexedSeeds input.partition.stateBlock stateSeeds.val.val
  let reverse:=buildRuntimeReverseQuotient P input.packing.index input.partition input.arcs
  let outgoing:=propagateWitnessDAGMin reverse.val
    (runtimeReverseQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) outSeeds.val
  let inState:=buildStoredPullback input.partition.stateBlock incoming.val
  let outState:=buildStoredPullback input.partition.stateBlock outgoing.val
  let base:=buildWitnessMaxTable inState.val.val outState.val.val
  have hn:=buildRuntimeNativeEntries_cost P input.packing
  have hnb:=buildStoredPullback_cost native.val.val input.partition.stateBlock
  have hf:=buildRuntimeQuotient_cost P input.packing.index input.partition input.arcs
  have his:=buildWitnessMacroSeeds_cost tables.macroFlag G.u G.v nativeBlock.val.val G.w
  have hi:=propagateWitnessDAGMin_cost forward.val
    (runtimeQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) inSeeds.val
  have hps:=buildWitnessMacroSeeds_cost tables.macroFlag G.u G.v (fun v =>v) G.w
  have hss:=buildStoredPullback_cost input.physical physicalSeeds.val
  have hos:=buildWitnessIndexedSeeds_cost input.partition.stateBlock stateSeeds.val.val
  have hr:=buildRuntimeReverseQuotient_cost P input.packing.index input.partition input.arcs
  have ho:=propagateWitnessDAGMin_cost reverse.val
    (runtimeReverseQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) outSeeds.val
  have hic:=buildStoredPullback_cost input.partition.stateBlock incoming.val
  have hoc:=buildStoredPullback_cost input.partition.stateBlock outgoing.val
  have hb:=buildWitnessMaxTable_cost inState.val.val outState.val.val
  have hfl : forward.val.l ≤ input.arcs.length :=by
    change (filterLocalQuotientArcs P (fun z =>input.partition.stateBlock (input.packing.index z)) input.arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  have hrl : reverse.val.l ≤ input.arcs.length :=by
    change (filterLocalQuotientArcs P (fun z =>input.partition.stateBlock (input.packing.index z)) input.arcs).val.length ≤ _
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  change native.cost=5*G.n at hn
  change nativeBlock.cost=4*G.n at hnb
  change forward.cost ≤ _ at hf
  change inSeeds.cost ≤ _ at his
  change incoming.cost ≤ 8*input.partition.size+17*forward.val.l+1 at hi
  change physicalSeeds.cost ≤ _ at hps
  change stateSeeds.cost=4*input.packing.arrays.inverse.size at hss
  change outSeeds.cost ≤ _ at hos
  change reverse.cost ≤ _ at hr
  change outgoing.cost ≤ 8*input.partition.size+17*reverse.val.l+1 at ho
  change inState.cost=4*input.packing.arrays.inverse.size at hic
  change outState.cost=4*input.packing.arrays.inverse.size at hoc
  change base.cost ≤ 11*input.packing.arrays.inverse.size at hb
  unfold buildRuntimeBaseWitnesses
  simp only [Comp.cost,List.length_append]
  change native.cost+nativeBlock.cost+forward.cost+inSeeds.cost+incoming.cost+physicalSeeds.cost+
    stateSeeds.cost+outSeeds.cost+reverse.cost+outgoing.cost+inState.cost+outState.cost+base.cost ≤ _
  omega

end SSSP.Local
