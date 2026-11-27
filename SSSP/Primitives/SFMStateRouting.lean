import SSSP.Primitives.RegisterDyadicRawState
import SSSP.Primitives.SFMStoredRoutingTree

/-! Consume the actual routing population into the retained SFM frame. The
returned scalar arrays, rather than their initialized zero predecessors, are
used by every later descriptor operation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withRouting {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (routing : DyadicRoutingColumns capacity state.layout.nodes state.layout.padded live)
    (spans : routing.spanSignature=state.layout.routing.spanSignature) :
    RegisterDyadicState capacity slots k live := by
  have hl := congrArg (fun p=>p.1) spans
  have hu := congrArg (fun p=>p.2.1) spans
  have hleft := congrArg (fun p=>p.2.2.1) spans
  have hright := congrArg (fun p=>p.2.2.2) spans
  change routing.lower.table.span=state.layout.lower.table.span at hl
  change routing.upper.table.span=state.layout.upper.table.span at hu
  change routing.left.table.span=state.layout.left.table.span at hleft
  change routing.right.table.span=state.layout.right.table.span at hright
  exact {
    state with
    layout := {state.layout with routing := routing}
    memory_disjoint := by
      simpa only [RegisterDyadicLayout.lower,RegisterDyadicLayout.upper,
        RegisterDyadicLayout.left,RegisterDyadicLayout.right,hl,hu,hleft,hright] using state.memory_disjoint }

@[inline] noncomputable def populateRouting {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower width : ℕ) (positive : 0<width) (power : ∃ height,width=2^height)
    (interval : lower+width≤state.layout.padded) (room : root.val+(2*width-1)≤state.layout.nodes) :
    Comp (RegisterDyadicState capacity slots k live) := by
  let written := Comp.invoke fun _=>state.layout.routing.populate root lower width positive power interval room
  have spans : written.val.spanSignature=state.layout.routing.spanSignature :=
    DyadicRoutingColumns.populate_spanSignature _ _ _ _ _ _ _ _
  exact { val := state.withRouting written.val spans, trace := written.trace }

theorem populateRouting_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower width : ℕ) (positive : 0<width) (power : ∃ height,width=2^height)
    (interval : lower+width≤state.layout.padded) (room : root.val+(2*width-1)≤state.layout.nodes) :
    (state.populateRouting root lower width positive power interval room).cost=42*width-28 := by
  change (Comp.invoke fun _=>state.layout.routing.populate root lower width positive power interval room).cost=42*width-28
  rw [Comp.invoke_cost,DyadicRoutingColumns.populate_cost]
  omega

/-- The retained frame uses precisely the populated routing output. -/
theorem populateRouting_complete {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower height : ℕ) (interval : lower+2^height≤state.layout.padded)
    (room : root.val+(2*2^height-1)≤state.layout.nodes) :
    (state.populateRouting root lower (2^height) (Nat.two_pow_pos _) ⟨height,rfl⟩ interval room).val.layout.routing.CompleteTree
      root lower height := by
  exact DyadicRoutingColumns.populate_complete _ _ _ _ _ _

/-- Geometry of a population call consuming an arbitrary retained width
register whose power-of-two identity is only an erased certificate. -/
theorem populateRouting_complete_of_eq {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (root : Fin state.layout.nodes)
    (lower width height : ℕ) (positive : 0<width) (power : width=2^height)
    (interval : lower+width≤state.layout.padded) (room : root.val+(2*width-1)≤state.layout.nodes) :
    (state.populateRouting root lower width positive ⟨height,power⟩ interval room).val.layout.routing.CompleteTree
      root lower height := by
  subst width
  exact populateRouting_complete state root lower height interval room

end RegisterDyadicState
end SSSP.Primitives
