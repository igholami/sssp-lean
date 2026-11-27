import SSSP.Local.RetainedOwnerBoundaryStepSemantics

/-! Exact erased record effects of the two boundary slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem recordBoundary_val (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child : Fin G.n) :
    (recordBoundary input state component pivot child).val=
      if state.firstValue component=0 then (state.setFirst component (pivot.val+1) (child.val+1)).val else
      if state.firstValue component=pivot.val+1 then state else
        (state.setSecond component (pivot.val+1) (child.val+1)).val :=by
  by_cases empty : state.firstValue component=0
  · simp [recordBoundary,Comp.bind_val',Comp.wordAdd_val,Comp.wordZeroGuard_val,readRetainedScalar_val,empty]
  · by_cases duplicate : state.firstValue component=pivot.val+1 <;>
      simp [recordBoundary,Comp.bind_val',Comp.wordAdd_val,Comp.wordZeroGuard_val,
        Comp.branchValue_val,Comp.emit_val,readRetainedScalar_val,empty,duplicate]

 theorem recordBoundary_first (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child u : Fin G.n) :
    (recordBoundary input state component pivot child).val.firstValue u=
      if state.firstValue component=0 then (if component=u then pivot.val+1 else state.firstValue u)
      else state.firstValue u :=by
  rw [recordBoundary_val]
  by_cases empty : state.firstValue component=0
  · simp only [empty,↓reduceIte,BoundaryState.setFirst_value]
  · simp only [empty,↓reduceIte]
    split <;> simp only [BoundaryState.setSecond_first]

 theorem recordBoundary_second (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child u : Fin G.n) :
    (recordBoundary input state component pivot child).val.secondValue u=
      if state.firstValue component=0 ∨state.firstValue component=pivot.val+1 then state.secondValue u
      else (if component=u then pivot.val+1 else state.secondValue u) :=by
  rw [recordBoundary_val]
  by_cases empty : state.firstValue component=0
  · simp only [empty,true_or,↓reduceIte,BoundaryState.setFirst_second]
  · by_cases duplicate : state.firstValue component=pivot.val+1 <;>
      simp only [empty,duplicate,Nat.add_one_ne_zero,false_or,true_or,↓reduceIte,BoundaryState.setSecond_value]

end SSSP.Local.RetainedOwnerResidual
