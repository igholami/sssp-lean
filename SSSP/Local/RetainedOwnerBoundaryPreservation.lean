import SSSP.Local.RetainedOwnerBoundaryScan

/-! Boundary extraction never changes the retained pivot/component columns. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem boundaryEdgeStep_components (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (child : Fin G.n) :
    (boundaryEdgeStep input state child).val.components=state.components :=by
  unfold boundaryEdgeStep
  simp only [Comp.bind_val',Comp.branchValue_val]
  split
  · rfl
  · simp only [Comp.bind_val',Comp.branchValue_val]
    split
    · simp only [Comp.bind_val',Comp.branchValue_val]
      split
      · rfl
      · simp only [Comp.bind_val',recordBoundary_components]
    · simp only [Comp.bind_val',Comp.branchValue_val]
      split
      · simp only [Comp.bind_val',recordBoundary_components]
      · rfl

 theorem scanBoundaries_components (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BoundaryState input),
    (scanBoundaries input remaining bound state).val.components=state.components :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val]
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have tail:=ih (by omega) (boundaryEdgeStep input state child).val
      have first:=boundaryEdgeStep_components input state child
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val]
      change (scanBoundaries input remaining (by omega) (boundaryEdgeStep input state child).val).val.components=state.components
      exact tail.trans first

end SSSP.Local.RetainedOwnerResidual
