import SSSP.Local.RetainedOwnerBoundaryEdgeFamily

/-! Full scan correctness: all boundary events are present, and all earlier
stored neighbors survive. Families of size at most two come from the paper. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
attribute [local irreducible] BoundaryState.ValidSlots BoundaryState.HasPivot
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem scanBoundaries_family (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BoundaryState input)
      (family : Fin G.n→Finset (Fin G.n)) (card : ∀row,(family row).card≤2)
      (valid : ∀row,state.ValidSlots row (family row))
      (members : ∀child c p,boundaryEvent input state.components child=some (c,p)→p∈family c),
    (∀row,(scanBoundaries input remaining bound state).val.ValidSlots row (family row)) ∧
    (∀row r,state.HasPivot row r→(scanBoundaries input remaining bound state).val.HasPivot row r) ∧
    (∀child : Fin G.n,child.val<remaining→∀c p,boundaryEvent input state.components child=some (c,p)→
      (scanBoundaries input remaining bound state).val.HasPivot c p) :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state family card valid members
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
      exact ⟨valid,fun row r seen=>seen,fun child impossible=>False.elim (Nat.not_lt_zero _ impossible)⟩
  | succ remaining ih=>
      intro bound state family card valid members
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let vertex : Fin G.n:=⟨remaining,indexBound⟩
      let next:=(boundaryEdgeStep input state vertex).val
      have sourceEq : next.components=state.components:=boundaryEdgeStep_components input state vertex
      have step:=boundaryEdgeStep_family input state family card valid vertex (members vertex)
      have nextMembers : ∀child c p,boundaryEvent input next.components child=some (c,p)→p∈family c :=by
        intro child c p event
        rw [sourceEq] at event
        exact members child c p event
      have tail:=ih (by omega) next family card step.1 nextMembers
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (∀row,(scanBoundaries input remaining (by omega) next).val.ValidSlots row (family row)) ∧_
      refine ⟨tail.1,fun row r seen=>tail.2.1 row r (step.2.1 row r seen),?_⟩
      intro child lower c p event
      by_cases last : child.val=remaining
      · have same : child=vertex:=Fin.ext last
        subst child
        exact tail.2.1 c p (step.2.2 c p event)
      · apply tail.2.2 child (by omega) c p
        rw [sourceEq]
        exact event

end SSSP.Local.RetainedOwnerResidual
