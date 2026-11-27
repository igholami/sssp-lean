import SSSP.Primitives.RegisterDyadicAllocation

/-! Allocate from the actual retained size register. The equality transports
only array index types; it does not execute a cast, regenerate cells, or use
the mathematical type index as a runtime loop count. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] allocateRegisterDyadicState

@[inline] noncomputable def allocateRegisterDyadicStateWithSize {capacity slots : ℕ}
    (sizeWord : ℕ) (size_eq : sizeWord=slots) (k nodes padded words : ℕ)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (nodesPositive : 0<nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*nodes+9*slots+words+57≤capacity) :
    Comp (RegisterDyadicAllocation slots k nodes padded words before live) :=
  let run := allocateRegisterDyadicState sizeWord k nodes padded words
    (by rw [size_eq];exact slotsPositive) keysPositive nodesPositive before live bounded disjoint
    (by rw [size_eq];exact space)
  {val := Eq.mp (congrArg (fun n=>RegisterDyadicAllocation n k nodes padded words before live) size_eq) run.val
   trace := run.trace}

theorem allocateRegisterDyadicStateWithSize_cost {capacity slots : ℕ}
    (sizeWord : ℕ) (size_eq : sizeWord=slots) (k nodes padded words : ℕ)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (nodesPositive : 0<nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*nodes+9*slots+words+57≤capacity) :
    (allocateRegisterDyadicStateWithSize sizeWord size_eq k nodes padded words slotsPositive keysPositive nodesPositive
      before live bounded disjoint space).cost=72*nodes+72*slots+305 := by
  change (allocateRegisterDyadicState sizeWord k nodes padded words _ keysPositive nodesPositive
    before live bounded disjoint _).cost=_
  rw [allocateRegisterDyadicState_cost,size_eq]

end SSSP.Primitives
