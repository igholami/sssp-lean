import SSSP.Primitives.SFMLayoutParameters

/-! Once-computed counters shared by every routing component of a packed
forest. The width and height are returned blocking-cache registers. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure SFMPackedComponentParameters where
  width : ℕ
  height : ℕ
  fuel : ℕ
  nodeCount : ℕ
  width_eq : width=2^height
  fuel_eq : fuel=height+1
  nodeCount_eq : nodeCount=2*width-1

@[inline] def buildSFMPackedComponentParameters (width height : ℕ) (power : width=2^height) :
    Comp SFMPackedComponentParameters := by
  let fuel := Comp.wordAdd height 1
  let twice := Comp.emit .wordShift (width <<< 1)
  let nodes := Comp.wordSub twice.val 1
  exact {
    val := ⟨width,height,fuel.val,nodes.val,power,rfl,by simp only [nodes,twice,Comp.wordSub_val,Comp.emit_val,Nat.shiftLeft_eq];omega⟩
    trace := fuel.trace++twice.trace++nodes.trace }

theorem buildSFMPackedComponentParameters_cost (width height : ℕ) (power : width=2^height) :
    (buildSFMPackedComponentParameters width height power).cost=3 := rfl

namespace SFMPackedComponentParameters

theorem positive (parameters : SFMPackedComponentParameters) : 1≤parameters.width ∧ 0<parameters.nodeCount := by
  have hp := Nat.two_pow_pos parameters.height
  rw [←parameters.width_eq] at hp
  rw [parameters.nodeCount_eq]
  omega

end SFMPackedComponentParameters
end SSSP.Primitives
