import SSSP.Primitives.SFMPackedFillSuccess
import SSSP.Primitives.SFMPackedFillStepCost

/-! Linear scalar-operation bound for the actual packed forward initializer.
Each populated tree and all its descriptor scans are paid by its geometric
width, including the final padded tree. No reserved capacity is filled. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedComponents_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (dimensions : SFMPackedDimensions slots)
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (reserved : state.arenaCapacity=dimensions.descriptorCapacity)
    (usedBound : state.arena.contents.table.written≤count*(2*parameters.height+1)) :
    (fillSFMPackedComponents state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq).cost≤(if base<sizeWord then 665*(slots-base+parameters.width)+2 else 2) := by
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
      have stepBudget := fillSFMPackedStep_cost state roots parameters sizeWord base count cursor size_eq nodes_eq
        padded_eq widthBound base_eq cursor_eq active space
      have tail := fillSFMPackedComponents_cost dimensions updated.state updated.roots parameters sizeWord
        updated.nextBase updated.nextCount updated.nextCursor size_eq updated.nodes_eq updated.padded_eq
        widthBound nextBase nextCursor nextReserved nextUsed
      rw [fillSFMPackedComponents]
      simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordLt_cost,Comp.wordLt_val,
        Comp.branchValue_cost,Comp.branchValue_val,decide_eq_true active,dite_true,if_pos active,
        Comp.invoke_cost,Comp.invoke_val]
      rw [stepRun]
      simp only [Comp.bind_cost',Comp.branchValue_cost,Comp.branchValue_val,Comp.invoke_cost]
      have positive := parameters.positive.1
      by_cases nextActive : updated.nextBase<sizeWord
      · rw [if_pos nextActive] at tail
        have nextInside : updated.nextBase<slots := by rw [size_eq] at nextActive;exact nextActive
        have nextBaseValue := updated.base_eq
        omega
      · rw [if_neg nextActive] at tail
        omega
  · rw [fillSFMPackedComponents]
    simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordLt_cost,Comp.wordLt_val,
      Comp.branchValue_cost,Comp.branchValue_val,decide_eq_false active,
      Bool.false_eq_true,dite_false,if_neg active,Comp.pure_cost]
    omega

termination_by slots-base
decreasing_by
  have positive := parameters.positive.1
  have nextBase := updated.base_eq
  omega

end SSSP.Primitives
