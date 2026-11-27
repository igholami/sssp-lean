import SSSP.Primitives.FibonacciHeapModel
import SSSP.Model.ControlPrimitives

/-! Executed lexicographic edge comparison, including both short-circuit
branches. The old comparator is retained only as a mathematical reference. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

@[inline] noncomputable def countedEdgeKeyLe (a b : EdgeKey) : Comp Bool :=
  (Comp.realLt a.weight b.weight).bind fun less=>
  (Comp.branchValue less).bind fun selected=>
    if selected then Comp.pure selected else
      (Comp.realLe a.weight b.weight).bind fun le=>
      (Comp.branchValue le).bind fun selected=>
        if selected then Comp.wordLe a.idx b.idx else Comp.pure selected

theorem countedEdgeKeyLe_reference (a b : EdgeKey) :
    (countedEdgeKeyLe a b).val=(edgeKeyLeM a b).val :=by
  by_cases less : a.weight<b.weight <;>by_cases le : a.weight≤b.weight <;>
    simp [countedEdgeKeyLe,edgeKeyLeM,Comp.realLt,Comp.realLe,less,le]

theorem countedEdgeKeyLe_correct (a b : EdgeKey) :
    (countedEdgeKeyLe a b).val=true ↔a≤b :=by
  rw [countedEdgeKeyLe_reference]
  exact edgeKeyLeM_val a b

theorem countedEdgeKeyLe_cost (a b : EdgeKey) : (countedEdgeKeyLe a b).cost≤5 :=by
  by_cases less : a.weight<b.weight <;>by_cases le : a.weight≤b.weight <;>
    simp [countedEdgeKeyLe,Comp.realLt,Comp.realLe,less,le,Comp.bind,
      Comp.cost,Comp.branchValue,Comp.wordLe,Comp.pure,Comp.emit]
end SSSP.Primitives
