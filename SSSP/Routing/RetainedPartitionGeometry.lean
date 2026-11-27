import SSSP.Primitives.RetainedBlockRouting
import SSSP.Primitives.RetainedTreeSource
import SSSP.Routing.PartitionParentSpecification

/-! Operational partition parents from two flat scalar ID matrices and owned
block-routing columns. No row division, general multiplication, lookup closure
or semantic RootedForest accessor is executed by these callbacks. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedPartitionIDs (capacity v L : ℕ) (live : List (ScalarSpan capacity)) where
  part : RetainedScalarArray capacity (Fin v) (L*v)
  parent : RetainedScalarArray capacity (Fin v) (L*v)
  partOwned : ScalarArrayOwnership live part
  parentOwned : ScalarArrayOwnership live parent

namespace RetainedPartitionIDs
variable {capacity v L : ℕ} {live : List (ScalarSpan capacity)}

/-- Allocation of the block-routing cache preserves the read-only matrices. -/
def extendRouting {n : ℕ} {before : ScalarArena capacity}
    (ids : RetainedPartitionIDs capacity v L live) (routing : RetainedBlockRouting n v before live) :
    RetainedPartitionIDs capacity v L (routing.starts.span::routing.offsets.span::routing.ids.span::live) where
  part:=ids.part
  parent:=ids.parent
  partOwned:=⟨by simp [ids.partOwned.1],routing.ids_owned.2⟩
  parentOwned:=⟨by simp [ids.parentOwned.1],routing.ids_owned.2⟩

end RetainedPartitionIDs

private theorem matrix_leaf_index_bound (v L n : ℕ) (hv : 0<v) (hL : 0<L)
    (sizeEq : n=(L+1)*v) (node : Fin n) : node.val-v<L*v :=by
  have bound : node.val<(L+1)*v:=lt_of_lt_of_eq node.isLt sizeEq
  rw [Nat.add_mul,Nat.one_mul] at bound
  have positive:=Nat.mul_pos hL hv
  omega

noncomputable def readRetainedPartitionParentCode {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (node : Fin n) : Comp ℕ :=by
  let depth:=readRetainedScalar routing.ids routing.ids_owned node
  let start:=readRetainedScalar routing.starts routing.starts_owned node
  have depthEq : depth.val=node.val/v :=by
    rw [readRetainedScalar_val]
    exact congrArg Prod.fst (routing.entries node)
  let zero:=Comp.emit .wordCmp (decide (depth.val=0))
  let stopped:=Comp.emit .branch zero.val
  let answer : Comp ℕ:=if empty : stopped.val=true then Comp.pure 0 else
    let inside:=Comp.emit .wordCmp (decide (depth.val<L))
    let selectedBranch:=Comp.emit .branch inside.val
    let selected : Comp (Fin v):=if internal : selectedBranch.val=true then
      have bound : node.val<L*v :=by
        apply (Nat.div_lt_iff_lt_mul hv).mp
        rw [←depthEq]
        exact of_decide_eq_true internal
      readRetainedScalar ids.parent ids.parentOwned ⟨node.val,bound⟩
    else
      let index:=Comp.emit .wordSub (node.val-v)
      have bound : index.val<L*v :=matrix_leaf_index_bound v L n hv hL sizeEq node
      let result:=readRetainedScalar ids.part ids.partOwned ⟨index.val,bound⟩
      ⟨result.val,index.trace++result.trace⟩
    let base:=Comp.emit .wordSub (start.val-v)
    let parent:=Comp.emit .wordAdd (base.val+selected.val.val)
    let code:=Comp.emit .wordAdd (parent.val+1)
    ⟨code.val,inside.trace++selectedBranch.trace++selected.trace++base.trace++parent.trace++code.trace⟩
  exact ⟨answer.val,depth.trace++start.trace++zero.trace++stopped.trace++answer.trace⟩

/-- Erased heap-content view of the callback. The execution uses addressed
readers above; this expression is used only to state its value theorem. -/
noncomputable def retainedPartitionParentCodeView {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (node : Fin n) : ℕ :=
  let depth:=routing.ids.cells[node.val]'(by rw [routing.ids.size_eq];exact node.isLt)
  let start:=routing.starts.cells[node.val]'(by rw [routing.starts.size_eq];exact node.isLt)
  if zero : depth=0 then 0 else
    let selected : Fin v:=if internal : depth<L then
      have bound : node.val<L*v :=by
        apply (Nat.div_lt_iff_lt_mul hv).mp
        have eq : routing.ids.cells[node.val]'(by rw [routing.ids.size_eq];exact node.isLt)=node.val/v :=
          congrArg Prod.fst (routing.entries node)
        rw [←eq]
        exact internal
      ids.parent.cells[node.val]'(by rw [ids.parent.size_eq];exact bound)
    else ids.part.cells[node.val-v]'(by rw [ids.part.size_eq];exact matrix_leaf_index_bound v L n hv hL sizeEq node)
    start-v+selected.val+1

@[simp] theorem readRetainedPartitionParentCode_val {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (node : Fin n) :
    (readRetainedPartitionParentCode routing ids hv hL sizeEq node).val=
      retainedPartitionParentCodeView routing ids hv hL sizeEq node :=by
  unfold readRetainedPartitionParentCode retainedPartitionParentCodeView
  simp only [Comp.emit_val,readRetainedScalar_val,decide_eq_true_eq]
  split_ifs <;>(try simp only [readRetainedScalar_val]) <;>rfl

theorem readRetainedPartitionParentCode_cost {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (node : Fin n) :
    (readRetainedPartitionParentCode routing ids hv hL sizeEq node).cost≤20 :=by
  unfold readRetainedPartitionParentCode
  dsimp only
  split_ifs
  all_goals
    simp only [Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,readRetainedScalar_cost,Comp.emit_cost,Comp.pure_cost]
    omega

@[inline] def readRetainedPartitionDepth {capacity v n : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (routing : RetainedBlockRouting n v before live) (node : Fin n) : Comp ℕ :=
  readRetainedScalar routing.ids routing.ids_owned node

@[simp] theorem readRetainedPartitionDepth_cost {capacity v n : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (routing : RetainedBlockRouting n v before live) (node : Fin n) :
    (readRetainedPartitionDepth routing node).cost=4 :=readRetainedScalar_cost _ _ _

@[simp] theorem readRetainedPartitionDepth_val {capacity v n : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (routing : RetainedBlockRouting n v before live) (node : Fin n) :
    (readRetainedPartitionDepth routing node).val=node.val/v :=
  (readRetainedScalar_val _ _ _).trans (congrArg Prod.fst (routing.entries node))

/-- The forest is an erased specification. Parent/depth inputs to tree
preprocessing are the concrete addressed callbacks, with their full traces. -/
noncomputable def retainedPartitionTreeSource {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (forest : RootedForest n)
    (parentEq : ∀i,retainedPartitionParentCodeView routing ids hv hL sizeEq i=encodedTreeParent (forest.parent i))
    (depthEq : ∀i,forest.depth i=i.val/v) : RetainedTreeSource forest where
  sizeWord:=routing.ids.span.length
  size_eq:=routing.ids.span_length_eq
  readParent:=readRetainedPartitionParentCode routing ids hv hL sizeEq
  parent_eq:=fun i=>(readRetainedPartitionParentCode_val routing ids hv hL sizeEq i).trans (parentEq i)
  readDepth:=readRetainedPartitionDepth routing
  depth_eq:=fun i=>(readRetainedPartitionDepth_val routing i).trans (depthEq i).symm

theorem retainedPartitionTreeSource_parent_cost {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (forest : RootedForest n)
    (parentEq : ∀i,retainedPartitionParentCodeView routing ids hv hL sizeEq i=encodedTreeParent (forest.parent i))
    (depthEq : ∀i,forest.depth i=i.val/v) (i : Fin n) :
    ((retainedPartitionTreeSource routing ids hv hL sizeEq forest parentEq depthEq).readParent i).cost≤20 :=
  readRetainedPartitionParentCode_cost routing ids hv hL sizeEq i

theorem retainedPartitionTreeSource_depth_cost {capacity v L n : ℕ}
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (routing : RetainedBlockRouting n v before live)
    (ids : RetainedPartitionIDs capacity v L
      (routing.starts.span::routing.offsets.span::routing.ids.span::live))
    (hv : 0<v) (hL : 0<L) (sizeEq : n=(L+1)*v) (forest : RootedForest n)
    (parentEq : ∀i,retainedPartitionParentCodeView routing ids hv hL sizeEq i=encodedTreeParent (forest.parent i))
    (depthEq : ∀i,forest.depth i=i.val/v) (i : Fin n) :
    ((retainedPartitionTreeSource routing ids hv hL sizeEq forest parentEq depthEq).readDepth i).cost=4 :=
  readRetainedPartitionDepth_cost routing i

end SSSP.Routing
