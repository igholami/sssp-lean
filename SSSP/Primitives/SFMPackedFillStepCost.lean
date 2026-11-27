import SSSP.Primitives.SFMPackedFillStepSuccess
import SSSP.Primitives.SFMComponentRebuildCost
import SSSP.Primitives.SFMPackedCapacityArithmetic

/-! Scalar trace bound for one packed initialization step. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
private theorem traceLength {α : Type} (run : Comp α) : run.cost=run.trace.length := rfl

theorem fillSFMPackedStep_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord)
    (space : state.arena.contents.table.written+(2*parameters.height+1)≤state.arenaCapacity) :
    (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq active).cost≤660*parameters.width := by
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
  have rebuildBudget := populated.val.rebuildComponent_cost owner upper root parameters.fuel tree
    parameters.fuel_eq owner.val upper.val space
  have clipBound : upper.val-owner.val≤parameters.width := by
    change (packedWordMin (base+parameters.width) sizeWord).val-base≤parameters.width
    rw [packedWordMin_val]
    have h:=Nat.min_le_left (base+parameters.width) sizeWord
    omega
  have routingBudget := state.populateRouting_cost root base parameters.width
    (by have h:=parameters.positive.1;omega) ⟨parameters.height,parameters.width_eq⟩ interval nodeRoom
  change (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).cost≤
    550*parameters.height+62*(upper.val-owner.val)+240 at rebuildBudget
  dsimp only [populated,root,owner,upper] at rebuildBudget routingBudget clipBound
  have linear := packedComponent_metadata_linear parameters
  unfold fillSFMPackedStep
  simp only [Comp.cost,List.length_append]
  simp only [←traceLength]
  simp only [Comp.bindCertified_cost,Comp.branchValue_cost,Comp.wordAdd_cost,packedWordMin_cost,Comp.invoke_cost]
  simp only [Comp.wordAdd_val]
  split
  · simp only [Comp.pure_cost]
    omega
  · simp only [Comp.bind_cost',Comp.invoke_cost,SFMHandleColumn.write_cost,Comp.bindCertified_cost,
      Comp.wordAdd_cost,Comp.pure_cost]
    omega

end SSSP.Primitives
