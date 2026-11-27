import SSSP.Local.RetainedOwnerBoundaryPairSpec
import SSSP.Local.RetainedOwnerBoundaryPreservation
import SSSP.Local.RetainedOwnerBoundaryNeighborhoods
import SSSP.Local.RetainedOwnerBoundaryInitialSemantics

/-! The complete boundary pass preserves actual original-edge child witnesses.
No witness is synthesized by a semantic lookup after construction. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
attribute [local irreducible] BoundaryState.PairsValid reserveBoundaryColumns
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem boundaryEdgeStep_pairs (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) (state : BoundaryState input) (same : state.components=source)
    (valid : BoundaryState.PairsValid source state) (child : Fin G.n) :
    BoundaryState.PairsValid source (boundaryEdgeStep input state child).val :=by
  rw [boundaryEdgeStep_val]
  cases emitted : boundaryEvent input state.components child with
  | none=>exact valid
  | some pair=>
      rcases pair with ⟨component,pivot⟩
      apply recordBoundary_pairs input source state valid component pivot child
      rw [←same]
      exact emitted

 theorem scanBoundaries_pairs (input : RetainedMSTSelectionInput G T root capacity live)
    (source : ComponentState input) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BoundaryState input),state.components=source→
    BoundaryState.PairsValid source state→BoundaryState.PairsValid source (scanBoundaries input remaining bound state).val :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state same valid
      rw [scanBoundaries]
      simpa only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val] using valid
  | succ remaining ih=>
      intro bound state same valid
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have next:=boundaryEdgeStep_pairs input source state same valid child
      have nextSource:=(boundaryEdgeStep_components input state child).trans same
      have tail:=ih (by omega) (boundaryEdgeStep input state child).val nextSource next
      rw [scanBoundaries]
      simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_val]
      exact tail

 theorem initialBoundary_pairs (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (columns : BoundaryColumns input) :
    BoundaryState.PairsValid (initialBoundaryState input components columns).components
      (initialBoundaryState input components columns) :=by
  unfold BoundaryState.PairsValid
  intro row pivot
  constructor
  · intro seen
    rw [initialBoundary_first] at seen
    omega
  · intro seen
    rw [initialBoundary_second] at seen
    omega

 theorem buildBoundaryNeighborhoods_pairs (input : RetainedMSTSelectionInput G T root capacity live)
    (components : ComponentState input) (space : input.graph.arena.cursor+12+4*input.graph.nWord≤capacity) :
    BoundaryState.PairsValid (buildBoundaryNeighborhoods input components space).val.state.components
      (buildBoundaryNeighborhoods input components space).val.state :=by
  let columns:=(reserveBoundaryColumns input space).val
  let frame:=columns.frame
  let initial:=initialBoundaryState input components columns
  have valid:=initialBoundary_pairs input components columns
  have result:=scanBoundaries_pairs frame initial.components frame.graph.nWord (le_refl _) initial rfl valid
  have same:=scanBoundaries_components frame frame.graph.nWord (le_refl _) initial
  change BoundaryState.PairsValid (scanBoundaries frame frame.graph.nWord (le_refl _) initial).val.components
    (scanBoundaries frame frame.graph.nWord (le_refl _) initial).val
  rw [same]
  exact result

end SSSP.Local.RetainedOwnerResidual
