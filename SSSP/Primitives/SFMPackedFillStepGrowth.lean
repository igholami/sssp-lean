import SSSP.Primitives.SFMPackedFillStepSuccess
import SSSP.Primitives.SFMComponentPrefixGrowth
import SSSP.Primitives.SFMComponentCapacityFrame

/-! Descriptor space used by an executed packed initialization step. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedStep_prefix_growth {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord)
    (space : state.arena.contents.table.written+(2*parameters.height+1)≤state.arenaCapacity)
    (output : SFMPackedStepResult (capacity:=capacity) (slots:=slots) (k:=k) (live:=live) base count cursor parameters)
    (outputRun : (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq active).val=some output) :
    state.arena.contents.table.written≤output.state.arena.contents.table.written ∧
      output.state.arena.contents.table.written≤state.arena.contents.table.written+(2*parameters.height+1) := by
  have activeSlots : base<slots := by rw [size_eq] at active;exact active
  have room := packedTree_room slots parameters.width count base cursor parameters.positive.1
    widthBound base_eq (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq) activeSlots
  let root : Fin state.layout.nodes := ⟨cursor,by rw [nodes_eq];exact room.2.2.2⟩
  have interval : base+parameters.width≤state.layout.padded := by rw [padded_eq];exact room.1
  have nodeRoom : root.val+(2*parameters.width-1)≤state.layout.nodes := by
    change cursor+(2*parameters.width-1)≤state.layout.nodes;rw [nodes_eq];exact room.2.1
  let populated := state.populateRouting root base parameters.width (by have h:=parameters.positive.1;omega)
    ⟨parameters.height,parameters.width_eq⟩ interval nodeRoom
  have tree := state.populateRouting_complete_of_eq root base parameters.width parameters.height
    (by have h:=parameters.positive.1;omega) parameters.width_eq interval nodeRoom
  let owner : Fin slots := ⟨base,activeSlots⟩
  let upper : Fin (slots+1) := ⟨(packedWordMin (base+parameters.width) sizeWord).val,by rw [packedWordMin_val,size_eq];have h:=Nat.min_le_right (base+parameters.width) slots;omega⟩
  unfold fillSFMPackedStep at outputRun
  simp only [Comp.bindCertified_val,Comp.branchValue_val,Comp.invoke_val,Comp.wordAdd_val] at outputRun
  split at outputRun
  · simp only [Comp.pure_val,reduceCtorEq] at outputRun
  · rename_i updated _ _ _ _
    have initRun : (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).val=some updated := by assumption
    have growth := populated.val.rebuildComponent_prefix_growth owner upper root parameters.fuel tree
      parameters.fuel_eq owner.val upper.val space updated initRun
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.pure_val] at outputRun
    have stateEq : updated=output.state := congrArg SFMPackedStepResult.state (Option.some.inj outputRun)
    rw [←stateEq]
    exact growth

theorem fillSFMPackedStep_arenaCapacity {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord)
    (space : state.arena.contents.table.written+(2*parameters.height+1)≤state.arenaCapacity)
    (output : SFMPackedStepResult (capacity:=capacity) (slots:=slots) (k:=k) (live:=live) base count cursor parameters)
    (outputRun : (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq active).val=some output) :
    output.state.arenaCapacity=state.arenaCapacity := by
  have activeSlots : base<slots := by rw [size_eq] at active;exact active
  have room := packedTree_room slots parameters.width count base cursor parameters.positive.1
    widthBound base_eq (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq) activeSlots
  let root : Fin state.layout.nodes := ⟨cursor,by rw [nodes_eq];exact room.2.2.2⟩
  have interval : base+parameters.width≤state.layout.padded := by rw [padded_eq];exact room.1
  have nodeRoom : root.val+(2*parameters.width-1)≤state.layout.nodes := by
    change cursor+(2*parameters.width-1)≤state.layout.nodes;rw [nodes_eq];exact room.2.1
  let populated := state.populateRouting root base parameters.width (by have h:=parameters.positive.1;omega)
    ⟨parameters.height,parameters.width_eq⟩ interval nodeRoom
  have tree := state.populateRouting_complete_of_eq root base parameters.width parameters.height
    (by have h:=parameters.positive.1;omega) parameters.width_eq interval nodeRoom
  let owner : Fin slots := ⟨base,activeSlots⟩
  let upper : Fin (slots+1) := ⟨(packedWordMin (base+parameters.width) sizeWord).val,by rw [packedWordMin_val,size_eq];have h:=Nat.min_le_right (base+parameters.width) slots;omega⟩
  unfold fillSFMPackedStep at outputRun
  simp only [Comp.bindCertified_val,Comp.branchValue_val,Comp.invoke_val,Comp.wordAdd_val] at outputRun
  split at outputRun
  · simp only [Comp.pure_val,reduceCtorEq] at outputRun
  · rename_i updated _ _ _ _
    have initRun : (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).val=some updated := by assumption
    have growth := populated.val.rebuildComponent_arenaCapacity owner upper root parameters.fuel tree
      parameters.fuel_eq owner.val upper.val updated initRun
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.pure_val] at outputRun
    have stateEq : updated=output.state := congrArg SFMPackedStepResult.state (Option.some.inj outputRun)
    rw [←stateEq]
    exact growth

end SSSP.Primitives
