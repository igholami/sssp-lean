import SSSP.Primitives.SFMPackedFillSuccess

/-! Initial prefix usage and unread reservation of the actual packed scan. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedComponents_storage {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (dimensions : SFMPackedDimensions slots)
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (reserved : state.arenaCapacity=dimensions.descriptorCapacity)
    (usedBound : state.arena.contents.table.written≤count*(2*parameters.height+1))
    (output : SFMPackedFilled capacity slots k live)
    (run : (fillSFMPackedComponents state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq).val=some output) :
    output.state.arenaCapacity=dimensions.descriptorCapacity ∧
      output.state.arena.contents.table.written≤output.componentCount*(2*parameters.height+1) := by
  by_cases active : base<sizeWord
  · have activeSlots : base<slots := by rw [size_eq] at active;exact active
    have space : state.arena.contents.table.written+(2*parameters.height+1)≤state.arenaCapacity := by
      have bound := packedInitialDescriptorRoom dimensions parameters widthBound base count
        state.arena.contents.table.written base_eq activeSlots usedBound
      omega
    have stepSuccess := fillSFMPackedStep_success state roots parameters sizeWord base count cursor
      size_eq nodes_eq padded_eq widthBound base_eq cursor_eq active space
    cases stepRun : (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq
        padded_eq widthBound base_eq cursor_eq active).val with
    | none => exact False.elim (stepSuccess stepRun)
    | some updated =>
      have nextBase : updated.nextBase=updated.nextCount*parameters.width := by
        rw [updated.base_eq,updated.count_eq]
        exact (packedTree_advance parameters.width count base cursor base_eq
          (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).1
      have nextCursor : updated.nextCursor=updated.nextCount*parameters.nodeCount := by
        rw [updated.cursor_eq,updated.count_eq,parameters.nodeCount_eq]
        exact (packedTree_advance parameters.width count base cursor base_eq
          (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).2
      have nextReserved : updated.state.arenaCapacity=dimensions.descriptorCapacity :=
        (fillSFMPackedStep_arenaCapacity state roots parameters sizeWord base count cursor size_eq nodes_eq
          padded_eq widthBound base_eq cursor_eq active space updated stepRun).trans reserved
      have growth := fillSFMPackedStep_prefix_growth state roots parameters sizeWord base count cursor size_eq nodes_eq
        padded_eq widthBound base_eq cursor_eq active space updated stepRun
      have nextUsed : updated.state.arena.contents.table.written≤updated.nextCount*(2*parameters.height+1) := by
        rw [updated.count_eq]
        nlinarith [growth.2]
      have tail := fillSFMPackedComponents_storage dimensions updated.state updated.roots parameters sizeWord
        updated.nextBase updated.nextCount updated.nextCursor size_eq updated.nodes_eq updated.padded_eq
        widthBound nextBase nextCursor nextReserved nextUsed output
      rw [fillSFMPackedComponents] at run
      simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val,decide_eq_true active,
        dite_true,Comp.invoke_val] at run
      rw [stepRun] at run
      exact tail run
  · rw [fillSFMPackedComponents] at run
    simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val,decide_eq_false active,
      Bool.false_eq_true,dite_false,Comp.pure_val] at run
    have same:=Option.some.inj run
    rw [←same]
    exact ⟨reserved,usedBound⟩

termination_by slots-base
decreasing_by
  have positive := parameters.positive.1
  have nextBase := updated.base_eq
  omega

end SSSP.Primitives
