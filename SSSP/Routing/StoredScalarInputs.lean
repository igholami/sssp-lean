import SSSP.Primitives.CountedStorage

/-! Scalar input copies reserve a fixed frame and use indexed writes. No
inhabitance assumption is needed for an empty finite identifier type: the
empty case allocates only its three-word header. The nonempty case uses the
head merely as the denotation of unread reserved cells; copyScalarList proves
that all returned cells were overwritten before being exposed. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

/-- Inline proof-carrying view of the shared fixed-capacity scalar copier. -/
noncomputable def copyStoredScalarInput {α : Type} (kind : ScalarCell α) (values : List α) :
    Comp {out : Array α //out.toList=values} :=
  let run:=copyScalarListWithoutFallback kind values
  ⟨⟨run.val,copyScalarListWithoutFallback_toList kind values⟩,run.trace⟩

@[simp] theorem copyStoredScalarInput_toList {α : Type} (kind : ScalarCell α) (values : List α) :
    (copyStoredScalarInput kind values).val.val.toList=values :=
  (copyStoredScalarInput kind values).val.property

theorem copyStoredScalarInput_cost {α : Type} (kind : ScalarCell α) (values : List α) :
    (copyStoredScalarInput kind values).cost≤16*values.length+17 :=
  copyScalarListWithoutFallback_cost kind values

end SSSP.Routing
