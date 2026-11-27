import SSSP.Primitives.RegisterDyadicOperations

/-! Erased observations of the three physical key stores performed by decrease.
The minimum expressions describe the returned columns; they do not construct
replacement runtime columns or decode signed registers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem decrease_node_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots)
    (value : RegisterKeyEntry k) (node : Fin state.layout.nodes) :
    ((state.decrease i value).val.nodeMinimum.entry node).denote =
      if node=state.nodeOf.view i then
        min (state.nodeMinimum.entry node).denote value.denote
      else (state.nodeMinimum.entry node).denote := by
  simp only [decrease,Comp.bind_val',Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,
    SFMHandleColumn.read_val]
  by_cases same : node=state.nodeOf.view i
  · subst node
    rw [RegisterKeyColumns.write_same,RegisterKeyEntry.compMin_val,RegisterKeyColumns.read_val]
    simp only [ite_true]
  · rw [RegisterKeyColumns.write_other _ _ _ _ (Ne.symm same)]
    simp only [same,ite_false]

theorem decrease_descriptor_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots)
    (value : RegisterKeyEntry k) (owner : Fin slots) :
    ((state.decrease i value).val.descriptorMinimum.entry owner).denote =
      if owner=state.nodeOwner.view (state.nodeOf.view i) then
        min (state.descriptorMinimum.entry owner).denote value.denote
      else (state.descriptorMinimum.entry owner).denote := by
  simp only [decrease,Comp.bind_val',Comp.bindCertified_val,Comp.invoke_val,Comp.pure_val,
    SFMHandleColumn.read_val]
  by_cases same : owner=state.nodeOwner.view (state.nodeOf.view i)
  · subst owner
    rw [RegisterKeyColumns.write_same,RegisterKeyEntry.compMin_val,RegisterKeyColumns.read_val]
    simp only [ite_true]
  · rw [RegisterKeyColumns.write_other _ _ _ _ (Ne.symm same)]
    simp only [same,ite_false]

@[simp] theorem decrease_descriptorHigh {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots) (value : RegisterKeyEntry k) :
    (state.decrease i value).val.descriptorHigh=state.descriptorHigh := rfl

@[simp] theorem decrease_arena {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots) (value : RegisterKeyEntry k) :
    (state.decrease i value).val.arena=state.arena := rfl

@[simp] theorem decrease_cutFlag {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (i : Fin slots) (value : RegisterKeyEntry k) :
    (state.decrease i value).val.cutFlag=state.cutFlag := rfl

end RegisterDyadicState
end SSSP.Primitives
