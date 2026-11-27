import SSSP.Local.RetainedOwnerBoundaryNeighborhoods
import SSSP.Local.RetainedOwnerBoundaryInitialSemantics
import SSSP.Local.RetainedOwnerBoundaryEvent

/-! Every stored boundary pivot/edge code is at most the original node count.
These are ordinary consequences of the actual writes, not caller assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
attribute [local irreducible] BoundaryState.Bounded

variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem boundaryEdgeStep_bounded (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (bounded : state.Bounded) (child : Fin G.n) :
    (boundaryEdgeStep input state child).val.Bounded :=by
  rw [boundaryEdgeStep_val]
  cases event : boundaryEvent input state.components child with
  | none=>exact bounded
  | some pair=>
      rcases pair with ⟨component,pivot⟩
      exact recordBoundary_bounded input state bounded component pivot child

 theorem scanBoundaries_bounded (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BoundaryState input),state.Bounded→
    (scanBoundaries input remaining bound state).val.Bounded :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state bounded
      rw [scanBoundaries]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using bounded
  | succ remaining ih=>
      intro bound state bounded
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have next:=boundaryEdgeStep_bounded input state bounded child
      have tail:=ih (by omega) (boundaryEdgeStep input state child).val next
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val]
      exact tail

attribute [local irreducible] reserveBoundaryColumns

 theorem buildBoundaryNeighborhoods_bounded (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    (buildBoundaryNeighborhoods input components space).val.state.Bounded :=by
  let columns:=(reserveBoundaryColumns input space).val
  let frame:=columns.frame
  let initial:=initialBoundaryState input components columns
  have bounded:=initialBoundary_bounded input components columns
  have result:=scanBoundaries_bounded frame frame.graph.nWord (le_refl _) initial bounded
  change (scanBoundaries frame frame.graph.nWord (le_refl _) initial).val.Bounded
  exact result

end SSSP.Local.RetainedOwnerResidual
