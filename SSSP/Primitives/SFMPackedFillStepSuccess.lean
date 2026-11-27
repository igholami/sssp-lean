import SSSP.Primitives.SFMPackedFillStep
import SSSP.Primitives.SFMComponentInitializationSuccess

/-! Capacity and nonempty clipped geometry ensure the executed packed step
returns its produced state. The reservation premise is a storage invariant,
which the full initializer must derive from its allocated descriptor capacity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedStep_success {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord)
    (space : state.arena.contents.table.written+(2*parameters.height+1)≤state.arenaCapacity) :
    (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq active).val≠none := by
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
  have nonempty : owner.val<upper.val := by
    change base<(packedWordMin (base+parameters.width) sizeWord).val
    rw [packedWordMin_val,size_eq]
    exact (packedTree_high slots parameters.width base parameters.positive.1 activeSlots).1
  have ends : upper.val≤base+2^parameters.height := by
    change (packedWordMin (base+parameters.width) sizeWord).val≤base+2^parameters.height
    rw [packedWordMin_val,←parameters.width_eq]
    exact Nat.min_le_left _ _
  obtain ⟨finished,run⟩ := populated.val.initializeComponent_success owner upper root parameters.fuel tree
    parameters.fuel_eq space nonempty le_rfl ends
  unfold fillSFMPackedStep
  simp only [Comp.bindCertified_val,Comp.branchValue_val,Comp.invoke_val,Comp.wordAdd_val,packedWordMin_val]
  split
  · have failed : (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).val=none := by assumption
    rw [run] at failed
    contradiction
  · simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.pure_val]
    intro impossible
    cases impossible

end SSSP.Primitives
