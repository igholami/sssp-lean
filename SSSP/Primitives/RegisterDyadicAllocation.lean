import SSSP.Primitives.SFMAllocationViews

/-! Actual allocation of the dyadic backend's mutable columns. The supplied
key columns are input storage. All remaining ordinary columns are initialized
by counted loops; the descriptor capacity is reserved and remains unread.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] allocateDyadicRouting initializeSFMHandleColumn
  initializeRegisterKeyColumns SFMNodePrefixColumn.reserve initializeRetainedScalarArray

structure RegisterDyadicAllocation {capacity : ℕ} (slots k nodes padded words : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  routing : DyadicRoutingAllocation nodes padded before live
  nodeOf : SFMHandleAllocation slots nodes routing.after routing.inventory
  nodeMinimum : RegisterKeyAllocation nodes k nodeOf.after nodeOf.inventory
  nodeOwner : SFMHandleAllocation nodes slots nodeMinimum.after nodeMinimum.inventory
  high : SFMHandleAllocation slots (slots+1) nodeOwner.after nodeOwner.inventory
  minimum : RegisterKeyAllocation slots k high.after high.inventory
  contents : SFMNodePrefixColumn.Allocation words nodes minimum.after minimum.inventory
  begin : SFMHandleAllocation slots (words+1) contents.after contents.inventory
  finish : SFMHandleAllocation slots (words+1) begin.after begin.inventory
  flags : RetainedScalarAllocation Bool slots finish.after finish.inventory
  beginZero : ∀ i : Fin slots,begin.raw.table.cells[i.val]'(by rw [begin.raw.table.size_eq];exact i.isLt)=0
  finishZero : ∀ i : Fin slots,finish.raw.table.cells[i.val]'(by rw [finish.raw.table.size_eq];exact i.isLt)=0
  flagsFalse : ∀ i : Fin slots,flags.table.cells[i.val]'(by rw [flags.table.size_eq];exact i.isLt)=false

noncomputable def allocateRegisterDyadicState {capacity : ℕ} (slots k nodes padded words : ℕ)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (nodesPositive : 0<nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*nodes+9*slots+words+57≤capacity) :
    Comp (RegisterDyadicAllocation slots k nodes padded words before live) := by
  let routing := allocateDyadicRouting nodes padded nodesPositive before live bounded disjoint (by omega)
  have h0 := routing.val.cursor
  let nodeOf := initializeSFMHandleColumn slots nodes nodesPositive routing.val.after routing.val.inventory
    routing.val.bounded routing.val.disjoint (by rw [h0];omega)
  have h1 := nodeOf.val.raw.sfm_cursor
  let nodeMinimum := Comp.invoke fun _=>initializeRegisterKeyColumns nodes k keysPositive
    nodeOf.val.after nodeOf.val.inventory nodeOf.val.liveBound nodeOf.val.liveDisjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 ⊢
      rw [h1,h0];omega)
  have h2 := nodeMinimum.val.cursor
  let nodeOwner := initializeSFMHandleColumn nodes slots slotsPositive nodeMinimum.val.after nodeMinimum.val.inventory
    nodeMinimum.val.bounded nodeMinimum.val.disjoint (by
      rw [h2];dsimp only [SFMHandleAllocation.after] at h1 ⊢;rw [h1,h0];omega)
  have h3 := nodeOwner.val.raw.sfm_cursor
  let high := initializeSFMHandleColumn slots (slots+1) (Nat.zero_lt_succ _) nodeOwner.val.after nodeOwner.val.inventory
    nodeOwner.val.liveBound nodeOwner.val.liveDisjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 ⊢
      rw [h3,h2,h1,h0];omega)
  have h4 := high.val.raw.sfm_cursor
  let minimum := Comp.invoke fun _=>initializeRegisterKeyColumns slots k keysPositive high.val.after high.val.inventory
    high.val.liveBound high.val.liveDisjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 h4 ⊢
      rw [h4,h3,h2,h1,h0];omega)
  have h5 := minimum.val.cursor
  let contents := SFMNodePrefixColumn.reserve words nodes minimum.val.after minimum.val.inventory
    minimum.val.bounded minimum.val.disjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 h4 ⊢
      rw [h5,h4,h3,h2,h1,h0];omega)
  have h6 := contents.val.cursor
  let begin := initializeSFMHandleColumn slots (words+1) (Nat.zero_lt_succ _) contents.val.after contents.val.inventory
    contents.val.bounded contents.val.disjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 h4 ⊢
      rw [h6,h5,h4,h3,h2,h1,h0];omega)
  have h7 := begin.val.raw.sfm_cursor
  let finish := initializeSFMHandleColumn slots (words+1) (Nat.zero_lt_succ _) begin.val.after begin.val.inventory
    begin.val.liveBound begin.val.liveDisjoint (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 h4 h7 ⊢
      rw [h7,h6,h5,h4,h3,h2,h1,h0];omega)
  have h8 := finish.val.raw.sfm_cursor
  let flags := Comp.invoke fun _=>initializeRetainedScalarArray ScalarCell.bit false finish.val.after finish.val.inventory
    finish.val.liveBound finish.val.liveDisjoint slots (by
      dsimp only [SFMHandleAllocation.after] at h1 h3 h4 h7 h8 ⊢
      rw [h8,h7,h6,h5,h4,h3,h2,h1,h0];omega)
  exact {
    val := ⟨routing.val,nodeOf.val,nodeMinimum.val,nodeOwner.val,high.val,minimum.val,
      contents.val,begin.val,finish.val,flags.val,
      (fun i=>initializeSFMHandleColumn_at _ _ _ _ _ _ _ _ i),
      (fun i=>initializeSFMHandleColumn_at _ _ _ _ _ _ _ _ i),
      (fun i=>initializeRetainedScalarArray_at _ _ _ _ _ _ _ _ i)⟩
    trace := routing.trace++nodeOf.trace++nodeMinimum.trace++nodeOwner.trace++high.trace++
      minimum.trace++contents.trace++begin.trace++finish.trace++flags.trace }

private theorem allocationTraceLength {α : Type} (run : Comp α) : run.trace.length=run.cost := rfl

theorem allocateRegisterDyadicState_cost {capacity : ℕ} (slots k nodes padded words : ℕ)
    (slotsPositive : 0<slots) (keysPositive : 0<k) (nodesPositive : 0<nodes)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+9*nodes+9*slots+words+57≤capacity) :
    (allocateRegisterDyadicState slots k nodes padded words slotsPositive keysPositive nodesPositive
      before live bounded disjoint space).cost=72*nodes+72*slots+305 := by
  simp only [allocateRegisterDyadicState,Comp.cost,List.length_append]
  simp only [allocationTraceLength,Comp.invoke_cost,allocateDyadicRouting_cost,
    initializeSFMHandleColumn_cost,initializeRegisterKeyColumns_cost,SFMNodePrefixColumn.reserve_cost,
    initializeRetainedScalarArray_cost]
  omega

end SSSP.Primitives
