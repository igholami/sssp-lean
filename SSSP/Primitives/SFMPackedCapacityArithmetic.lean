import SSSP.Primitives.SFMPackedDimensions
import SSSP.Primitives.SFMPackedComponentParameters

/-! Capacity accounting for packed initialization. Every reservation bound
follows from the allocated dimensions, the maintained component counter, and
the proven two-boundary-path descriptor length. No operation-count premise is
introduced. These products are used only in erased arithmetic proofs. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem packedComponent_height_le {slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (widthBound : parameters.width ≤ 2*slots) :
    parameters.height ≤ dimensions.parameters.height+1 := by
  have covered : slots ≤ 2^dimensions.parameters.height := by
    apply (Nat.clog_le_iff_le_pow (by omega : 1<2)).mp
    rw [dimensions.parameters.height_eq]
  have powerBound : 2^parameters.height ≤ 2^(dimensions.parameters.height+1) := by
    rw [←parameters.width_eq,pow_succ]
    exact widthBound.trans (by omega)
  have bound := Nat.clog_le_of_le_pow powerBound
  rw [Nat.clog_pow 2 parameters.height (by omega)] at bound
  exact bound

theorem packedInitialDescriptorRoom {slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (widthBound : parameters.width ≤ 2*slots)
    (base count written : ℕ) (base_eq : base=count*parameters.width) (active : base<slots)
    (usedBound : written ≤ count*(2*parameters.height+1)) :
    written+(2*parameters.height+1) ≤ dimensions.descriptorCapacity := by
  have positive := parameters.positive.1
  have countBound : count+1 ≤ slots := by
    have hb : count ≤ base := by
      rw [base_eq]
      calc count=count*1 := by omega
           _ ≤ count*parameters.width := Nat.mul_le_mul_left count positive
    omega
  have heightBound := packedComponent_height_le dimensions parameters widthBound
  have factor : 2*parameters.height+1 ≤ 8*(dimensions.parameters.height+1) := by omega
  rw [dimensions.descriptorCapacity_eq]
  calc
    written+(2*parameters.height+1) ≤ (count+1)*(2*parameters.height+1) := by nlinarith
    _ ≤ slots*(2*parameters.height+1) := Nat.mul_le_mul_right _ countBound
    _ ≤ slots*(8*(dimensions.parameters.height+1)) := Nat.mul_le_mul_left _ factor
    _ = 8*slots*(dimensions.parameters.height+1) := by ring

theorem packedComponent_metadata_linear (parameters : SFMPackedComponentParameters) :
    parameters.height+1 ≤ parameters.width := by
  rw [parameters.width_eq]
  have bound : parameters.height < 2^parameters.height := Nat.lt_two_pow_self
  omega

end SSSP.Primitives
