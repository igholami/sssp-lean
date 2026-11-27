import SSSP.Local.RuntimeNativeEntryConstruction
import SSSP.Local.RuntimeOutgoingConstruction
import SSSP.Outer.WitnessedMacroSeeds
import SSSP.Outer.WitnessedIndexedSeeds
import SSSP.Primitives.StoredPullback
import SSSP.Primitives.WitnessedMaxima

/-! Actual attaining macro IDs for I₀, O₀ and B₀ on the runtime state packing.
The numerical threshold specification is recovered by forgetting these IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure RuntimeBaseWitnesses (input : PreparedRuntimeRadialGraph P) where
  incoming : Fin input.packing.arrays.inverse.size →WitnessedMinimum (Fin G.m)
  outgoing : Fin input.packing.arrays.inverse.size →WitnessedMinimum (Fin G.m)
  base : Fin input.packing.arrays.inverse.size →WitnessedMinimum (Fin G.m)
  incoming_eq : ∀v,WitnessedMinimum.value (incoming v)=I_0 P (input.packing.index.symm v)
  outgoing_eq : ∀v,WitnessedMinimum.value (outgoing v)=O_0 P (input.packing.index.symm v)
  base_eq : ∀v,WitnessedMinimum.value (base v)=B_0 P (input.packing.index.symm v)
  base_origin : ∀v w id,base v=some (w,id) →P.isMacro id=true ∧G.w id=w

noncomputable def buildRuntimeBaseWitnesses (tables : StoredRadialTables P)
    (input : PreparedRuntimeRadialGraph P) : Comp (RuntimeBaseWitnesses P input) := by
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
  have hflags : tables.macroFlag=P.isMacro :=funext tables.macro_eq
  have hn : nativeBlock.val.val=(fun v =>input.partition.stateBlock (input.packing.index (P.inNativeState v))) :=by
    funext v
    rw [nativeBlock.val.property,native.val.property]
  have his : witnessTableValue inSeeds.val=(buildMacroSeeds P.isMacro G.u G.v
      (fun v =>input.partition.stateBlock (input.packing.index (P.inNativeState v))) G.w).val :=by
    change witnessTableValue (buildWitnessMacroSeeds tables.macroFlag G.u G.v nativeBlock.val.val G.w).val=_
    rw [buildWitnessMacroSeeds_value,hflags,hn]
  have hi : witnessTableValue incoming.val=
      (buildRuntimeIncomingValues P input.packing.index input.partition input.arcs input.arcs_complete).val :=by
    change witnessTableValue (propagateWitnessDAGMin forward.val _ inSeeds.val).val=_
    rw [propagateWitnessDAGMin_value,his]
    rfl
  have hps : witnessTableValue physicalSeeds.val=(buildMacroSeeds P.isMacro G.u G.v (fun v =>v) G.w).val :=by
    change witnessTableValue (buildWitnessMacroSeeds tables.macroFlag G.u G.v (fun v =>v) G.w).val=_
    rw [buildWitnessMacroSeeds_value,hflags]
  have hss : witnessTableValue stateSeeds.val.val=
      (copyLocalPhysicalValues input.physical (buildMacroSeeds P.isMacro G.u G.v (fun v =>v) G.w).val
        (List.finRange input.packing.arrays.inverse.size)).val :=by
    funext v
    rw [copyLocalPhysicalValues_at _ _ _ v (List.mem_finRange v)]
    exact (congrArg WitnessedMinimum.value (stateSeeds.val.property v)).trans (congrFun hps (input.physical v))
  have hos : witnessTableValue outSeeds.val=(buildLocalOutgoingSeeds P input.physical input.partition.stateBlock).val :=by
    change witnessTableValue (buildWitnessIndexedSeeds input.partition.stateBlock stateSeeds.val.val).val=_
    rw [buildWitnessIndexedSeeds_value,hss]
    rfl
  have ho : witnessTableValue outgoing.val=
      (buildRuntimeOutgoingValues P input.packing.index input.partition input.physical input.arcs input.arcs_complete).val :=by
    change witnessTableValue (propagateWitnessDAGMin reverse.val _ outSeeds.val).val=_
    rw [propagateWitnessDAGMin_value,hos]
    rfl
  have hiState : ∀v,WitnessedMinimum.value (inState.val.val v)=I_0 P (input.packing.index.symm v) :=by
    intro v
    rw [inState.val.property]
    have hv:=congrFun hi (input.partition.stateBlock v)
    change WitnessedMinimum.value (incoming.val (input.partition.stateBlock v))=_ at hv
    have hc:=buildRuntimeIncomingValues_correct P input.packing.index input.partition input.arcs input.arcs_complete
      (input.packing.index.symm v)
    exact hv.trans (by simpa only [Equiv.apply_symm_apply] using hc)
  have hoState : ∀v,WitnessedMinimum.value (outState.val.val v)=O_0 P (input.packing.index.symm v) :=by
    intro v
    rw [outState.val.property]
    have hv:=congrFun ho (input.partition.stateBlock v)
    change WitnessedMinimum.value (outgoing.val (input.partition.stateBlock v))=_ at hv
    have hc:=buildRuntimeOutgoingValues_correct P input.packing.index input.partition input.physical input.physical_eq
      input.arcs input.arcs_complete (input.packing.index.symm v)
    exact hv.trans (by simpa only [Equiv.apply_symm_apply] using hc)
  have hiOrigin : ∀v w id,inState.val.val v=some (w,id) →P.isMacro id=true ∧G.w id=w :=by
    intro v w id h
    rw [inState.val.property] at h
    obtain ⟨B,hseed,hreach⟩:=propagateWitnessDAGMin_origin forward.val
      (runtimeQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) inSeeds.val _ w id h
    have hm:=buildWitnessMacroSeeds_origin tables.macroFlag G.u G.v nativeBlock.val.val G.w B w id hseed
    exact ⟨(tables.macro_eq id) ▸ hm.1,hm.2.1⟩
  have hoOrigin : ∀v w id,outState.val.val v=some (w,id) →P.isMacro id=true ∧G.w id=w :=by
    intro v w id h
    rw [outState.val.property] at h
    obtain ⟨B,hseed,hreach⟩:=propagateWitnessDAGMin_origin reverse.val
      (runtimeReverseQuotient_isDAG P input.packing.index input.partition input.arcs input.arcs_complete) outSeeds.val _ w id h
    obtain ⟨state,hblock,hstate⟩:=buildWitnessIndexedSeeds_origin input.partition.stateBlock stateSeeds.val.val B w id hseed
    rw [stateSeeds.val.property] at hstate
    have hm:=buildWitnessMacroSeeds_origin tables.macroFlag G.u G.v (fun v =>v) G.w _ w id hstate
    exact ⟨(tables.macro_eq id) ▸ hm.1,hm.2.1⟩
  exact {
    val := {
      incoming :=inState.val.val
      outgoing :=outState.val.val
      base :=fun v =>(base.val v).val
      incoming_eq :=hiState
      outgoing_eq :=hoState
      base_eq :=by
        intro v
        rw [(base.val v).property.2,hiState,hoState]
        rfl
      base_origin :=by
        intro v w id h
        rcases (base.val v).property.1 with he|he
        · exact hiOrigin v w id (he.symm.trans h)
        · exact hoOrigin v w id (he.symm.trans h) }
    trace :=native.trace++nativeBlock.trace++forward.trace++inSeeds.trace++incoming.trace++
      physicalSeeds.trace++stateSeeds.trace++outSeeds.trace++reverse.trace++outgoing.trace++
      inState.trace++outState.trace++base.trace }

end SSSP.Local
