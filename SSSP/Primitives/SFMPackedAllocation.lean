import SSSP.Primitives.SFMPackedDimensions
import SSSP.Primitives.SFMAllocationWithSize
import SSSP.Primitives.RegisterDyadicRawState

/-! One actual scalar frame for a packed forest. Four routing-node slots per
key suffice; the larger descriptor arena is reserved without filling it.
The returned state aliases the very columns produced by this allocation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] allocateRegisterDyadicStateWithSize allocateRegisterDyadicState

structure SFMPackedAllocation {capacity slots : ℕ} (dimensions : SFMPackedDimensions slots)
    (k : ℕ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RegisterDyadicAllocation slots k dimensions.nodes dimensions.padded
    dimensions.descriptorCapacity before live
  state : RegisterDyadicState capacity slots k allocation.inventory
  nodes_eq : state.layout.nodes=dimensions.nodes
  padded_eq : state.layout.padded=dimensions.padded
  reserved_eq : state.arenaCapacity=dimensions.descriptorCapacity
  empty : state.arena.contents.table.written=0

noncomputable def allocateSFMPackedFrame {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    Comp (SFMPackedAllocation dimensions k before live) := by
  have bounds := dimensions.bounds slotsPositive
  let run := Comp.invoke fun _=>allocateRegisterDyadicStateWithSize dimensions.sizeWord dimensions.sizeWord_eq
    k dimensions.nodes dimensions.padded dimensions.descriptorCapacity slotsPositive keysPositive
    bounds.2.2.2.1 before live bounded disjoint space
  let state := run.val.rawState keys bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 bounds.2.2.2.2
  exact {val:=⟨run.val,state,rfl,rfl,rfl,run.val.contents.empty⟩,trace:=run.trace}

theorem allocateSFMPackedFrame_cost {capacity slots k : ℕ}
    (dimensions : SFMPackedDimensions slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*dimensions.nodes+9*slots+dimensions.descriptorCapacity+57≤capacity) :
    (allocateSFMPackedFrame dimensions slotsPositive keysPositive before live bounded disjoint keys space).cost=
      360*slots+306 := by
  change (Comp.invoke fun _=>allocateRegisterDyadicStateWithSize dimensions.sizeWord dimensions.sizeWord_eq
    k dimensions.nodes dimensions.padded dimensions.descriptorCapacity slotsPositive keysPositive
    _ before live bounded disjoint space).cost=_
  rw [Comp.invoke_cost,allocateRegisterDyadicStateWithSize_cost,dimensions.nodes_eq]
  omega

end SSSP.Primitives
