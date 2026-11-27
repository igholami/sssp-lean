import SSSP.Primitives.SFMPackedFillStep
import SSSP.Primitives.SFMPackedRoutingPrefixUpdate
import SSSP.Primitives.SFMComponentRebuildRouting

/-! A successful executed packed step preserves all earlier roots and stores
a complete routing root for the new component. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedStep_routing_prefix {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord)
    (invariant : PackedRoutingPrefix state roots parameters count)
    (output : SFMPackedStepResult (capacity:=capacity) (slots:=slots) (k:=k) (live:=live) base count cursor parameters)
    (outputRun : (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq active).val=some output) :
    PackedRoutingPrefix output.state output.roots parameters output.nextCount := by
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
  have populatedPrefix:=state.populateRouting_packed_prefix roots parameters count cursor base invariant cursor_eq
    root rfl (by have h:=parameters.positive.1;omega) interval nodeRoom
  have currentTree : populated.val.layout.CompleteTreeWord cursor base parameters.height :=
    populated.val.layout.completeTreeWord_of_tree root base parameters.height tree
  unfold fillSFMPackedStep at outputRun
  simp only [Comp.bindCertified_val,Comp.branchValue_val,Comp.invoke_val,Comp.wordAdd_val] at outputRun
  split at outputRun
  · simp only [Comp.pure_val,reduceCtorEq] at outputRun
  · rename_i updated _ _ _ _
    have initRun : (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).val=some updated := by assumption
    have layout:=populated.val.rebuildComponent_routing owner upper root parameters.fuel tree parameters.fuel_eq
      owner.val upper.val updated initRun
    have oldPrefix:=PackedRoutingPrefix.layout_transfer roots parameters count populatedPrefix layout
    have treeAfter : updated.layout.CompleteTreeWord cursor (count*parameters.width) parameters.height := by
      rw [layout,←base_eq]
      exact currentTree
    have completed:=PackedRoutingPrefix.extend updated roots parameters count cursor room.2.2.1 room.2.2.2
      oldPrefix cursor_eq treeAfter
    simp only [Comp.bind_val',Comp.invoke_val,Comp.bindCertified_val,Comp.pure_val] at outputRun
    have same:=Option.some.inj outputRun
    rw [←same]
    simpa only [Comp.wordAdd_val] using completed

end SSSP.Primitives
