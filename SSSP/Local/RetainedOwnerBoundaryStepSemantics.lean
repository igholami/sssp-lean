import SSSP.Local.RetainedOwnerBoundaryStep

/-! Erased scalar-cell effects and ordinary word bounds of the boundary pass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace BoundaryState
variable {input : RetainedMSTSelectionInput G T root capacity live}
abbrev firstValue (state : BoundaryState input) (v : Fin G.n) : ℕ :=
  state.firstPivot.cells[v.val]'(by rw [state.firstPivot.size_eq];exact v.isLt)
abbrev firstEdge (state : BoundaryState input) (v : Fin G.n) : ℕ :=
  state.firstChild.cells[v.val]'(by rw [state.firstChild.size_eq];exact v.isLt)
abbrev secondValue (state : BoundaryState input) (v : Fin G.n) : ℕ :=
  state.secondPivot.cells[v.val]'(by rw [state.secondPivot.size_eq];exact v.isLt)
abbrev secondEdge (state : BoundaryState input) (v : Fin G.n) : ℕ :=
  state.secondChild.cells[v.val]'(by rw [state.secondChild.size_eq];exact v.isLt)

 theorem setFirst_value (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setFirst component pivot child).val.firstValue u=if component=u then pivot else state.firstValue u :=
  writeRetainedScalar_at state.firstPivot state.firstPivot_owned component u pivot
 theorem setFirst_edge (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setFirst component pivot child).val.firstEdge u=if component=u then child else state.firstEdge u :=
  writeRetainedScalar_at state.firstChild state.firstChild_owned component u child
 theorem setSecond_value (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setSecond component pivot child).val.secondValue u=if component=u then pivot else state.secondValue u :=
  writeRetainedScalar_at state.secondPivot state.secondPivot_owned component u pivot
 theorem setSecond_edge (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setSecond component pivot child).val.secondEdge u=if component=u then child else state.secondEdge u :=
  writeRetainedScalar_at state.secondChild state.secondChild_owned component u child

@[simp] theorem setFirst_second (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setFirst component pivot child).val.secondValue u=state.secondValue u :=rfl
@[simp] theorem setFirst_secondEdge (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setFirst component pivot child).val.secondEdge u=state.secondEdge u :=rfl
@[simp] theorem setSecond_first (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setSecond component pivot child).val.firstValue u=state.firstValue u :=rfl
@[simp] theorem setSecond_firstEdge (state : BoundaryState input) (component u : Fin G.n) (pivot child : ℕ) :
    (state.setSecond component pivot child).val.firstEdge u=state.firstEdge u :=rfl

def Bounded (state : BoundaryState input) : Prop :=∀v,
  state.firstValue v≤G.n ∧state.firstEdge v≤G.n ∧state.secondValue v≤G.n ∧state.secondEdge v≤G.n

 theorem setFirst_bounded (state : BoundaryState input) (bounded : state.Bounded)
    (component : Fin G.n) (pivot child : ℕ) (hp : pivot≤G.n) (he : child≤G.n) :
    (state.setFirst component pivot child).val.Bounded :=by
  intro u
  rw [setFirst_value,setFirst_edge,setFirst_second,setFirst_secondEdge]
  have old:=bounded u
  by_cases same : component=u <;> simp only [same,↓reduceIte] <;> omega
 theorem setSecond_bounded (state : BoundaryState input) (bounded : state.Bounded)
    (component : Fin G.n) (pivot child : ℕ) (hp : pivot≤G.n) (he : child≤G.n) :
    (state.setSecond component pivot child).val.Bounded :=by
  intro u
  rw [setSecond_value,setSecond_edge,setSecond_first,setSecond_firstEdge]
  have old:=bounded u
  by_cases same : component=u <;> simp only [same,↓reduceIte] <;> omega
end BoundaryState

 theorem recordBoundary_bounded (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (component pivot child : Fin G.n) :
    (recordBoundary input state component pivot child).val.Bounded :=by
  unfold recordBoundary
  simp only [Comp.bind_val',Comp.wordAdd_val]
  split
  · exact state.setFirst_bounded bounded component _ _ (Nat.succ_le_of_lt pivot.isLt) (Nat.succ_le_of_lt child.isLt)
  · simp only [Comp.bind_val',Comp.branchValue_val]
    split
    · exact bounded
    · exact state.setSecond_bounded bounded component _ _ (Nat.succ_le_of_lt pivot.isLt) (Nat.succ_le_of_lt child.isLt)

end SSSP.Local.RetainedOwnerResidual
