import SSSP.Primitives.SFMLayoutParameters
import SSSP.Model.ControlPrimitives

/-! Dimensions for packing many dyadic trees into one scalar frame. Key rows
stay contiguous; each routing tree occupies a disjoint node-ID interval.
The descriptor reservation is unread until individual nodes are appended. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] buildSFMLayoutParameters

structure SFMPackedDimensions (slots : ℕ) where
  sizeWord : ℕ
  sizeWord_eq : sizeWord=slots
  parameters : SFMLayoutParameters slots
  padded : ℕ
  nodes : ℕ
  descriptorCapacity : ℕ
  padded_eq : padded=2*slots
  descriptorCapacity_eq : descriptorCapacity=8*slots*(parameters.height+1)
  nodes_eq : nodes=4*slots

noncomputable def buildSFMPackedDimensions (sizeWord : ℕ) : Comp (SFMPackedDimensions sizeWord) := by
  let parameters := Comp.invoke fun _=>buildSFMLayoutParameters sizeWord
  let padded := Comp.emit .wordShift (sizeWord <<< 1)
  let nodes := Comp.emit .wordShift (sizeWord <<< 2)
  let descriptor := Comp.emit .wordShift (parameters.val.descriptorCapacity <<< 1)
  exact {
    val := {
      sizeWord := sizeWord
      sizeWord_eq := rfl
      parameters := parameters.val
      padded := padded.val
      nodes := nodes.val
      descriptorCapacity := descriptor.val
      descriptorCapacity_eq := by
        simp only [descriptor,Comp.emit_val,Nat.shiftLeft_eq,parameters.val.descriptorCapacity_eq]
        ring
      padded_eq := by simp only [padded,Comp.emit_val,Nat.shiftLeft_eq];omega
      nodes_eq := by simp only [nodes,Comp.emit_val,Nat.shiftLeft_eq];omega }
    trace := parameters.trace++padded.trace++nodes.trace++descriptor.trace }

theorem buildSFMPackedDimensions_cost (sizeWord : ℕ) :
    (buildSFMPackedDimensions sizeWord).cost=(buildSFMLayoutParameters sizeWord).cost+4 := by
  unfold buildSFMPackedDimensions
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>buildSFMLayoutParameters sizeWord).cost+1+1+1=(buildSFMLayoutParameters sizeWord).cost+4
  rw [Comp.invoke_cost]
  omega

namespace SFMPackedDimensions

theorem bounds {slots : ℕ} (dimensions : SFMPackedDimensions slots) (positive : 0<slots) :
    0<dimensions.padded ∧ slots≤dimensions.padded ∧ dimensions.padded≤2*slots ∧
    0<dimensions.nodes ∧ dimensions.nodes≤4*slots := by
  rw [dimensions.padded_eq,dimensions.nodes_eq]
  omega

end SFMPackedDimensions
end SSSP.Primitives
