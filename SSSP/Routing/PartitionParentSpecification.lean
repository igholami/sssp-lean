import Mathlib.Tactic

/-! Erased parent specification. Division and remainder here are never
executed by the retained parent-code reader. -/
set_option autoImplicit false
namespace SSSP.Routing
noncomputable def partitionParentWord (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v) (z : ℕ) : Option ℕ :=
  let d:=z/v
  let r : Fin v:=⟨z%v,Nat.mod_lt _ hv⟩
  if zero : d=0 then none else
  if internal : d<L then some ((d-1)*v+(parId ⟨d,internal⟩ r).val)
  else some ((L-1)*v+(partId ⟨L-1,by omega⟩ r).val)

end SSSP.Routing
