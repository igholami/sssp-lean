import SSSP.Primitives.BlockRoutingFullScan
import SSSP.Primitives.BlockRoutingColumnAllocation

/-! An owned block-routing table. Every output cell is written by the forward
scan; division and multiplication appear solely in erased correctness proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedBlockRouting {capacity : ℕ} (n B : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  after : ScalarArena capacity
  ids : RetainedScalarArray capacity ℕ n
  offsets : RetainedScalarArray capacity ℕ n
  starts : RetainedScalarArray capacity ℕ n
  ids_owned : ScalarArrayOwnership (starts.span::offsets.span::ids.span::live) ids
  offsets_owned : ScalarArrayOwnership (starts.span::offsets.span::ids.span::live) offsets
  starts_owned : ScalarArrayOwnership (starts.span::offsets.span::ids.span::live) starts
  width : ℕ
  width_eq : width=B
  count : ℕ
  count_eq : count=(n+B-1)/B
  entries : ∀i : Fin n,
    (ids.cells[i.val]'(by rw [ids.size_eq];exact i.isLt),
     offsets.cells[i.val]'(by rw [offsets.size_eq];exact i.isLt),
     starts.cells[i.val]'(by rw [starts.size_eq];exact i.isLt))=(i.val/B,i.val%B,(i.val/B)*B)
  cursor_eq : after.cursor=before.cursor+3+n+3+n+3+n
  bounded : ∀span∈starts.span::offsets.span::ids.span::live,span.limit≤after.cursor

noncomputable def buildRetainedBlockRouting {capacity : ℕ} (size width : ℕ)
    (positive : 1≤width) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size+3+size+3+size≤capacity) :
    Comp (RetainedBlockRouting size width before live) :=by
  let allocation:=allocateBlockRoutingColumns size before live bounded disjoint space
  let initial : BlockRoutingScanState capacity size width
      (allocation.val.starts.span::allocation.val.offsets.span::allocation.val.ids.span::live) := {
    columns:=allocation.val.columns
    width:=width
    width_eq:=rfl
    block:=allocation.val.ids.written
    offset:=allocation.val.offsets.written
    start:=allocation.val.starts.written
    offset_lt:=by rw [allocation.val.offsets_empty];omega
    position_eq:=by change allocation.val.ids.written=_;rw [allocation.val.ids_empty,allocation.val.offsets_empty];simp
    start_eq:=by rw [allocation.val.ids_empty,allocation.val.starts_empty];simp
    entries:=by intro i written;change i.val<allocation.val.ids.written at written;rw [allocation.val.ids_empty] at written;omega }
  let call:=Comp.emit .call ()
  let filled:=BlockRoutingScanState.scan initial
  let state:=filled.val.val
  have full : state.columns.used=size :=filled.val.property
  have same:=BlockRoutingScanState.scan_spans initial
  let ids:=state.columns.ids.completed full
  let offsets:=state.columns.offsets.completed (state.columns.offsets_written.trans full)
  let starts:=state.columns.starts.completed (state.columns.starts_written.trans full)
  have idsSpan : ids.span=allocation.val.ids.span :=same.1
  have offsetsSpan : offsets.span=allocation.val.offsets.span :=same.2.1
  have startsSpan : starts.span=allocation.val.starts.span :=same.2.2
  have inventory : starts.span::offsets.span::ids.span::live=
      allocation.val.starts.span::allocation.val.offsets.span::allocation.val.ids.span::live :=by
    rw [startsSpan,offsetsSpan,idsSpan]
  let count:=state.finishCount
  let result : RetainedBlockRouting size width before live := {
    after:=allocation.val.after
    ids:=ids
    offsets:=offsets
    starts:=starts
    ids_owned:=by rw [inventory];exact state.columns.ids_owned
    offsets_owned:=by rw [inventory];exact state.columns.offsets_owned
    starts_owned:=by rw [inventory];exact state.columns.starts_owned
    width:=state.width
    width_eq:=state.width_eq
    count:=count.val
    count_eq:=by rw [BlockRoutingScanState.finishCount_val,full]
    entries:=by intro i;exact state.entries i (by rw [full];exact i.isLt)
    cursor_eq:=allocation.val.cursor_eq
    bounded:=by rw [inventory];exact allocation.val.bounded }
  exact ⟨result,allocation.trace++call.trace++filled.trace++count.trace⟩

theorem buildRetainedBlockRouting_cost {capacity : ℕ} (size width : ℕ)
    (positive : 1≤width) (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor)
    (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+size+3+size+3+size≤capacity) :
    (buildRetainedBlockRouting size width positive before live bounded disjoint space).cost≤24*size+42 :=by
  unfold buildRetainedBlockRouting
  dsimp only
  simp only [Comp.cost,List.length_append]
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [asCost,allocateBlockRoutingColumns_cost,Comp.emit_cost,BlockRoutingScanState.finishCount_cost]
  have rest : ∀(spans : List (ScalarSpan capacity)) (state : BlockRoutingScanState capacity size width spans),
      state.scan.cost≤24*size+2 :=by
    intro spans state
    have h:=state.scan_cost
    have bound : size-state.columns.used≤size :=Nat.sub_le _ _
    omega
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (rest _ _) 37) 3)
  omega

@[inline] def RetainedBlockRouting.read {capacity n B : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (table : RetainedBlockRouting n B before live)
    (i : Fin n) : Comp (ℕ×ℕ×ℕ) :=
  Comp.bind (readRetainedScalar table.ids table.ids_owned i) fun id=>
  Comp.bind (readRetainedScalar table.offsets table.offsets_owned i) fun offset=>
  Comp.bind (readRetainedScalar table.starts table.starts_owned i) fun start=>
    Comp.pure (id,offset,start)

@[simp] theorem RetainedBlockRouting.read_cost {capacity n B : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (table : RetainedBlockRouting n B before live)
    (i : Fin n) : (table.read i).cost=12 :=by
  simp only [read,Comp.bind_cost',readRetainedScalar_cost,Comp.pure_cost]

@[simp] theorem RetainedBlockRouting.read_val {capacity n B : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (table : RetainedBlockRouting n B before live)
    (i : Fin n) : (table.read i).val=(i.val/B,i.val%B,(i.val/B)*B) :=by
  simpa only [read,Comp.bind_val',readRetainedScalar_val,Comp.pure_val] using table.entries i

end SSSP.Primitives
