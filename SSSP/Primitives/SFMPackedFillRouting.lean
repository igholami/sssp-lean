import SSSP.Primitives.SFMPackedFill
import SSSP.Primitives.SFMPackedFillStepRouting

/-! Final roots and component count of the executed packed forward scan.
No quotient, semantic root enumeration or reference tree replaces its output. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

theorem fillSFMPackedComponents_routing {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width ≤ 2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (countBound : count ≤ slots) (invariant : PackedRoutingPrefix state roots parameters count)
    (output : SFMPackedFilled capacity slots k live)
    (run : (fillSFMPackedComponents state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
      widthBound base_eq cursor_eq).val=some output) :
    PackedRoutingPrefix output.state output.roots parameters output.componentCount ∧
      output.state.layout.nodes=4*slots ∧ output.state.layout.padded=2*slots ∧
      output.componentCount ≤ slots ∧ slots ≤ output.componentCount*parameters.width := by
  rw [fillSFMPackedComponents] at run
  simp only [Comp.bindCertified_val,Comp.wordLt_val,Comp.branchValue_val] at run
  split_ifs at run with active
  · have activeWord : base<sizeWord := of_decide_eq_true active
    simp only [Comp.bindCertified_val,Comp.invoke_val,Comp.bind_val',Comp.branchValue_val] at run
    split at run
    · simp only [Comp.pure_val,reduceCtorEq] at run
    · rename_i next equation
      have stepRun : (fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq nodes_eq padded_eq
          widthBound base_eq cursor_eq activeWord).val=some next := equation
      have nextInvariant:=fillSFMPackedStep_routing_prefix state roots parameters sizeWord base count cursor size_eq nodes_eq
        padded_eq widthBound base_eq cursor_eq activeWord invariant next stepRun
      have nextBase : next.nextBase=next.nextCount*parameters.width := by
        rw [next.base_eq,next.count_eq]
        exact (packedTree_advance parameters.width count base cursor base_eq
          (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).1
      have nextCursor : next.nextCursor=next.nextCount*parameters.nodeCount := by
        rw [next.cursor_eq,next.count_eq,parameters.nodeCount_eq]
        exact (packedTree_advance parameters.width count base cursor base_eq
          (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).2
      have nextCountBound : next.nextCount ≤ slots := by
        have room:=packedTree_room slots parameters.width count base cursor parameters.positive.1 widthBound base_eq
          (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq) (by rw [size_eq] at activeWord;exact activeWord)
        rw [next.count_eq]
        omega
      simp only [Comp.invoke_val] at run
      exact fillSFMPackedComponents_routing next.state next.roots parameters sizeWord next.nextBase next.nextCount next.nextCursor
        size_eq next.nodes_eq next.padded_eq widthBound nextBase nextCursor nextCountBound nextInvariant output run
  · simp only [Comp.pure_val] at run
    have same:=Option.some.inj run
    rw [←same]
    refine ⟨invariant,nodes_eq,padded_eq,countBound,?_⟩
    have stopped : ¬base<sizeWord := by intro h;exact active (decide_eq_true h)
    change slots ≤ count*parameters.width
    omega
termination_by slots-base
decreasing_by
  rename_i next _ _
  have positive:=parameters.positive.1
  have activeSlots : base<slots := by rw [size_eq] at activeWord;exact activeWord
  have value:=next.base_eq
  omega

end SSSP.Primitives
