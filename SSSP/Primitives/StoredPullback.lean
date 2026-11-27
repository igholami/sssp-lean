import SSSP.Primitives.DependentTable

/-! Copy a retained array through retained integer identifiers. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def readStoredPullback {n m : ℕ} {α : Type}
    (index : Fin n →Fin m) (values : Fin m →α) (v : Fin n) :
    Comp {out : α //out=values (index v)} := by
  let id:=Comp.emit .arrayRead (index v)
  let value:=Comp.emit .arrayRead (values id.val)
  exact {val:=⟨value.val,rfl⟩,trace:=id.trace++value.trace}

@[simp] theorem readStoredPullback_cost {n m : ℕ} {α : Type}
    (index : Fin n →Fin m) (values : Fin m →α) (v : Fin n) :
    (readStoredPullback index values v).cost=2 :=rfl

noncomputable def buildStoredPullback {n m : ℕ} {α : Type}
    (index : Fin n →Fin m) (values : Fin m →α) :
    Comp {out : Fin n →α //∀v,out v=values (index v)} :=
  let rows:=buildDependentTable (readStoredPullback index values)
  {val:=⟨fun v =>(rows.val v).val,fun v =>(rows.val v).property⟩,trace:=rows.trace}

@[simp] theorem buildStoredPullback_cost {n m : ℕ} {α : Type}
    (index : Fin n →Fin m) (values : Fin m →α) :
    (buildStoredPullback index values).cost=4*n := by
  change (buildDependentTable (readStoredPullback index values)).cost=_
  rw [buildDependentTable_cost]
  simp only [readStoredPullback_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
  omega

end SSSP.Primitives
