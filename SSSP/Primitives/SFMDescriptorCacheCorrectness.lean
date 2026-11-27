import SSSP.Primitives.SFMDescriptorInstall

/-! Exact values written by the physical descriptor-cache stores. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem storeDescriptorCache_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) :
    ((state.storeDescriptorCache id high best).val.descriptorMinimum.entry id)=best := by
  simp only [storeDescriptorCache,Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,
    withDescriptorCache,RegisterKeyColumns.write_same]

theorem storeDescriptorCache_high {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) :
    ((state.storeDescriptorCache id high best).val.descriptorHigh.view id)=high := by
  simp only [storeDescriptorCache,Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,
    withDescriptorCache,SFMHandleColumn.write_same]

theorem storeDescriptorCache_other_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id other : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) (different : id≠other) :
    ((state.storeDescriptorCache id high best).val.descriptorMinimum.entry other)=state.descriptorMinimum.entry other := by
  simp only [storeDescriptorCache,Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,withDescriptorCache]
  exact RegisterKeyColumns.write_other _ _ _ _ different

theorem storeDescriptorCache_other_high {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id other : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) (different : id≠other) :
    ((state.storeDescriptorCache id high best).val.descriptorHigh.view other)=state.descriptorHigh.view other := by
  simp only [storeDescriptorCache,Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,withDescriptorCache]
  exact SFMHandleColumn.write_other _ _ _ _ different

end RegisterDyadicState
end SSSP.Primitives
