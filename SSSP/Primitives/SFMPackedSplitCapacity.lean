import SSSP.Primitives.SFMPackedCapacityArithmetic

/-! Storage charging for all proper packed splits. Initial component
boundaries plus recorded proper cuts form a partition into nonempty intervals,
so a further proper cut implies components+cuts < slots. The used-prefix
invariant follows actual append lengths; no work bound is assumed. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem packedSplitDescriptorRoom {slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (widthBound : parameters.width ≤ 2*slots)
    (components cuts written : ℕ)
    (used : written ≤ components*(2*parameters.height+1)+cuts*(4*parameters.height+2))
    (freeCut : components+cuts < slots) :
    written+2*(2*parameters.height+1) ≤ dimensions.descriptorCapacity := by
  have heightBound:=packedComponent_height_le dimensions parameters widthBound
  have factor : 4*parameters.height+2 ≤ 8*(dimensions.parameters.height+1) := by omega
  have initial : components*(2*parameters.height+1) ≤ components*(4*parameters.height+2) :=
    Nat.mul_le_mul_left components (by omega)
  have all : written ≤ (components+cuts)*(4*parameters.height+2) := by nlinarith
  have after : written+2*(2*parameters.height+1) ≤ (components+cuts+1)*(4*parameters.height+2) := by nlinarith
  rw [dimensions.descriptorCapacity_eq]
  calc
    written+2*(2*parameters.height+1) ≤ (components+cuts+1)*(4*parameters.height+2) := after
    _ ≤ slots*(4*parameters.height+2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ slots*(8*(dimensions.parameters.height+1)) := Nat.mul_le_mul_left _ factor
    _ = 8*slots*(dimensions.parameters.height+1) := by ring

end SSSP.Primitives
