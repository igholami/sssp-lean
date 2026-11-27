import SSSP.Local.RetainedOwnerBoundaryRecords
import SSSP.Local.RetainedOwnerBoundaryEvent

/-! Stored child handles witness the same actual boundary event as their
pivot slot. These certificates justify later parent-edge reads. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace BoundaryState
variable {input : RetainedMSTSelectionInput G T root capacity live}

def PairsValid (source : ComponentState input) (state : BoundaryState input) : Prop :=∀row pivot,
  (state.firstValue row=pivot.val+1→∃child : Fin G.n,state.firstEdge row=child.val+1 ∧
    boundaryEvent input source child=some (row,pivot)) ∧
  (state.secondValue row=pivot.val+1→∃child : Fin G.n,state.secondEdge row=child.val+1 ∧
    boundaryEvent input source child=some (row,pivot))

 theorem setFirst_pairs (source : ComponentState input) (state : BoundaryState input)
    (valid : PairsValid source state) (component pivot child : Fin G.n)
    (event : boundaryEvent input source child=some (component,pivot)) :
    PairsValid source (state.setFirst component (pivot.val+1) (child.val+1)).val :=by
  intro row q
  constructor
  · intro seen
    rw [setFirst_value] at seen
    by_cases same : component=row
    · simp only [same,↓reduceIte] at seen
      have pivotEq : pivot=q:=Fin.ext (by omega)
      subst row
      subst q
      refine ⟨child,?_,event⟩
      simp only [setFirst_edge,↓reduceIte]
    · simp only [same,↓reduceIte] at seen
      rw [setFirst_edge,if_neg same]
      exact (valid row q).1 seen
  · intro seen
    rw [setFirst_second] at seen
    rw [setFirst_secondEdge]
    exact (valid row q).2 seen

 theorem setSecond_pairs (source : ComponentState input) (state : BoundaryState input)
    (valid : PairsValid source state) (component pivot child : Fin G.n)
    (event : boundaryEvent input source child=some (component,pivot)) :
    PairsValid source (state.setSecond component (pivot.val+1) (child.val+1)).val :=by
  intro row q
  constructor
  · intro seen
    rw [setSecond_first] at seen
    rw [setSecond_firstEdge]
    exact (valid row q).1 seen
  · intro seen
    rw [setSecond_value] at seen
    by_cases same : component=row
    · simp only [same,↓reduceIte] at seen
      have pivotEq : pivot=q:=Fin.ext (by omega)
      subst row
      subst q
      refine ⟨child,?_,event⟩
      simp only [setSecond_edge,↓reduceIte]
    · simp only [same,↓reduceIte] at seen
      rw [setSecond_edge,if_neg same]
      exact (valid row q).2 seen
end BoundaryState

 theorem recordBoundary_pairs (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) (state : BoundaryState input) (valid : BoundaryState.PairsValid source state)
    (component pivot child : Fin G.n) (event : boundaryEvent input source child=some (component,pivot)) :
    BoundaryState.PairsValid source (recordBoundary input state component pivot child).val :=by
  rw [recordBoundary_val]
  split
  · exact BoundaryState.setFirst_pairs source state valid component pivot child event
  · split
    · exact valid
    · exact BoundaryState.setSecond_pairs source state valid component pivot child event

end SSSP.Local.RetainedOwnerResidual
