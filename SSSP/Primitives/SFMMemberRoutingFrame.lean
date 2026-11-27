import SSSP.Primitives.SFMStateRouting
import SSSP.Primitives.SFMNodeMemberCorrectness

/-! Populating fresh routing cells preserves earlier physical members and
cached minima. Only the selected member node's two interval cells are needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem withRouting_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (routing : DyadicRoutingColumns capacity state.layout.nodes state.layout.padded live)
    (spans : routing.spanSignature=state.layout.routing.spanSignature)
    (i : Fin slots) (correct : NodeMemberCorrect state i)
    (same : routing.observe (state.nodeOf.view i)=state.layout.routing.observe (state.nodeOf.view i)) :
    NodeMemberCorrect (state.withRouting routing spans) i := by
  have lower:=congrArg (fun p=>p.1.val) same
  have upper:=congrArg (fun p=>p.2.1.val) same
  change (routing.lower.view (state.nodeOf.view i)).val≤ i.val ∧
    i.val<(routing.upper.view (state.nodeOf.view i)).val ∧
    (∃ j : Fin slots,(routing.lower.view (state.nodeOf.view i)).val≤ j.val ∧
      j.val<(routing.upper.view (state.nodeOf.view i)).val ∧
      (state.nodeMinimum.entry (state.nodeOf.view i)).denote=(state.keys.entry j).denote) ∧
    (∀ j : Fin slots,(routing.lower.view (state.nodeOf.view i)).val≤ j.val →
      j.val<(routing.upper.view (state.nodeOf.view i)).val →
      (state.nodeMinimum.entry (state.nodeOf.view i)).denote≤(state.keys.entry j).denote)
  change (routing.lower.view (state.nodeOf.view i)).val=(state.layout.lower.view (state.nodeOf.view i)).val at lower
  change (routing.upper.view (state.nodeOf.view i)).val=(state.layout.upper.view (state.nodeOf.view i)).val at upper
  rw [lower,upper]
  exact correct

theorem populateRouting_preserves_member_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower width : ℕ) (positive : 0<width) (power : ∃ height,width=2^height)
    (interval : lower+width≤state.layout.padded) (room : root.val+(2*width-1)≤state.layout.nodes)
    (i : Fin slots) (correct : NodeMemberCorrect state i)
    (earlier : (state.nodeOf.view i).val<root.val) :
    NodeMemberCorrect (state.populateRouting root lower width positive power interval room).val i := by
  apply withRouting_preserves_member state _
    (DyadicRoutingColumns.populate_spanSignature state.layout.routing root lower width positive power interval room) i correct
  exact state.layout.routing.populate_observe_outside root lower width positive power interval room
    (state.nodeOf.view i) (Or.inl earlier)

end RegisterDyadicState
end SSSP.Primitives
