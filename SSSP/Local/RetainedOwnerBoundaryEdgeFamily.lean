import SSSP.Local.RetainedOwnerBoundaryFamily

/-! One actual parent-edge scan preserves all two-slot families and records
its emitted boundary event. The hypotheses are erased graph invariants. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem boundaryEdgeStep_family (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (family : Fin G.n→Finset (Fin G.n))
    (card : ∀row,(family row).card≤2) (valid : ∀row,state.ValidSlots row (family row))
    (child : Fin G.n) (member : ∀c p,boundaryEvent input state.components child=some (c,p)→p∈family c) :
    (∀row,(boundaryEdgeStep input state child).val.ValidSlots row (family row)) ∧
    (∀row r,state.HasPivot row r→(boundaryEdgeStep input state child).val.HasPivot row r) ∧
    (∀c p,boundaryEvent input state.components child=some (c,p)→
      (boundaryEdgeStep input state child).val.HasPivot c p) :=by
  rw [boundaryEdgeStep_val]
  cases emitted : boundaryEvent input state.components child with
  | none=>
      refine ⟨valid,fun row r seen=>seen,?_⟩
      intro c p impossible
      contradiction
  | some pair=>
      rcases pair with ⟨c,p⟩
      have hp:=member c p emitted
      refine ⟨recordBoundary_valid_all input state family valid c p child hp,
        recordBoundary_preserves_all input state family card valid c p child hp,?_⟩
      intro row pivot event
      have rowEq : row=c:=congrArg Prod.fst (Option.some.inj event).symm
      have pivotEq : pivot=p:=congrArg Prod.snd (Option.some.inj event).symm
      subst row
      subst pivot
      exact recordBoundary_contains_new input state family card valid c p child hp

end SSSP.Local.RetainedOwnerResidual
