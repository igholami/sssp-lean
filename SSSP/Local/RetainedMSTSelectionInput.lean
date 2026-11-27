import SSSP.Primitives.ReadonlyGraphInput
import SSSP.Local.OwnerDecomposition

/-! Physical MST/owner boundary. Every selection and rooting column below must
be supplied by the executed MST/rooting producer in the same live arena.
`T` and `rootedOfTree` occur only in erased correctness invariants. There is
intentionally no constructor that assigns fresh spans to list/function views. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

structure RetainedMSTSelectionInput (G : Multigraph) (T : SpanningTree G) (root : Fin G.n)
    (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  graph : ReadonlyGraphInput capacity G live
  isMST : T.IsMST
  rootWord : Fin G.n
  rootWord_eq : rootWord=root
  selectedCount : ℕ
  selectedCount_eq : selectedCount+1=graph.nWord
  selected : RetainedScalarArray capacity (Fin G.m) selectedCount
  flags : RetainedScalarArray capacity Bool G.m
  parentCode : RetainedScalarArray capacity ℕ G.n
  parentEdge : RetainedScalarArray capacity ℕ G.n
  depth : RetainedScalarArray capacity ℕ G.n
  order : RetainedScalarArray capacity (Fin G.n) G.n
  selected_owned : ScalarArrayOwnership live selected
  flags_owned : ScalarArrayOwnership live flags
  parentCode_owned : ScalarArrayOwnership live parentCode
  parentEdge_owned : ScalarArrayOwnership live parentEdge
  depth_owned : ScalarArrayOwnership live depth
  order_owned : ScalarArrayOwnership live order
  columns_disjoint : [graph.source.span,graph.target.span,graph.weight.span,selected.span,flags.span,
    parentCode.span,parentEdge.span,depth.span,order.span].Pairwise ScalarSpan.Disjoint
  selected_nodup : selected.cells.toList.Nodup
  selected_spec : selected.cells.toList.toFinset=T.edges
  flags_spec : ∀e : Fin G.m,flags.cells[e.val]'(by rw [flags.size_eq];exact e.isLt)=true ↔e∈T.edges
  parentCode_spec : ∀v : Fin G.n,parentCode.cells[v.val]'(by rw [parentCode.size_eq];exact v.isLt)=
    match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1
  parentEdge_bound : ∀v : Fin G.n,parentEdge.cells[v.val]'(by rw [parentEdge.size_eq];exact v.isLt)≤graph.mWord
  parentEdge_root : ∀v : Fin G.n,parentEdge.cells[v.val]'(by rw [parentEdge.size_eq];exact v.isLt)=0 ↔v=root
  parentEdge_spec : ∀v : Fin G.n,∀e : Fin G.m,
    parentEdge.cells[v.val]'(by rw [parentEdge.size_eq];exact v.isLt)=e.val+1 →
      e∈T.edges ∧∃p : Fin G.n,(rootedOfTree T root).parent v=some p ∧G.EdgeStep v p e
  depth_spec : ∀v : Fin G.n,depth.cells[v.val]'(by rw [depth.size_eq];exact v.isLt)=(rootedOfTree T root).depth v
  depth_bound : ∀v : Fin G.n,depth.cells[v.val]'(by rw [depth.size_eq];exact v.isLt)≤graph.nWord
  order_perm : order.cells.toList.Perm (List.finRange G.n)
  order_before : ∀v p : Fin G.n,(rootedOfTree T root).parent v=some p →
    order.cells.toList.idxOf p<order.cells.toList.idxOf v

namespace RetainedMSTSelectionInput
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def extend {α : Type} {length : ℕ} (input : RetainedMSTSelectionInput G T root capacity live)
    (allocation : RetainedScalarAllocation α length input.graph.arena live) :
    RetainedMSTSelectionInput G T root capacity (allocation.table.span::live) := {
  graph:=input.graph.extend allocation
  isMST:=input.isMST
  rootWord:=input.rootWord
  rootWord_eq:=input.rootWord_eq
  selectedCount:=input.selectedCount
  selectedCount_eq:=input.selectedCount_eq
  selected:=input.selected
  flags:=input.flags
  parentCode:=input.parentCode
  parentEdge:=input.parentEdge
  depth:=input.depth
  order:=input.order
  selected_owned:=allocation.preserveOwnership input.selected input.selected_owned
  flags_owned:=allocation.preserveOwnership input.flags input.flags_owned
  parentCode_owned:=allocation.preserveOwnership input.parentCode input.parentCode_owned
  parentEdge_owned:=allocation.preserveOwnership input.parentEdge input.parentEdge_owned
  depth_owned:=allocation.preserveOwnership input.depth input.depth_owned
  order_owned:=allocation.preserveOwnership input.order input.order_owned
  columns_disjoint:=input.columns_disjoint
  selected_nodup:=input.selected_nodup
  selected_spec:=input.selected_spec
  flags_spec:=input.flags_spec
  parentCode_spec:=input.parentCode_spec
  parentEdge_bound:=input.parentEdge_bound
  parentEdge_root:=input.parentEdge_root
  parentEdge_spec:=input.parentEdge_spec
  depth_spec:=input.depth_spec
  depth_bound:=input.depth_bound
  order_perm:=input.order_perm
  order_before:=input.order_before }

@[inline] def readSelectedCount (input : RetainedMSTSelectionInput G T root capacity live) : Comp ℕ :=
  Comp.emit .wordAdd (input.selectedCount+0)
@[inline] def readSelected (input : RetainedMSTSelectionInput G T root capacity live) (i : Fin input.selectedCount) : Comp (Fin G.m) :=
  readRetainedScalar input.selected input.selected_owned i
@[inline] def readFlag (input : RetainedMSTSelectionInput G T root capacity live) (e : Fin G.m) : Comp Bool :=
  readRetainedScalar input.flags input.flags_owned e
@[inline] def readParentCode (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) : Comp ℕ :=
  readRetainedScalar input.parentCode input.parentCode_owned v
@[inline] def readParentEdge (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) : Comp ℕ :=
  readRetainedScalar input.parentEdge input.parentEdge_owned v
@[inline] def readDepth (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) : Comp ℕ :=
  readRetainedScalar input.depth input.depth_owned v
@[inline] def readOrder (input : RetainedMSTSelectionInput G T root capacity live) (i : Fin G.n) : Comp (Fin G.n) :=
  readRetainedScalar input.order input.order_owned i

@[simp] theorem readSelectedCount_val (input : RetainedMSTSelectionInput G T root capacity live) :
    input.readSelectedCount.val=input.selectedCount :=by simp only [readSelectedCount,Comp.emit_val,Nat.add_zero]
@[simp] theorem readSelectedCount_cost (input : RetainedMSTSelectionInput G T root capacity live) : input.readSelectedCount.cost=1 :=rfl
@[simp] theorem readSelected_cost (input : RetainedMSTSelectionInput G T root capacity live) (i : Fin input.selectedCount) :
    (input.readSelected i).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readFlag_cost (input : RetainedMSTSelectionInput G T root capacity live) (e : Fin G.m) :
    (input.readFlag e).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readParentCode_cost (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (input.readParentCode v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readParentEdge_cost (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (input.readParentEdge v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readDepth_cost (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (input.readDepth v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readOrder_cost (input : RetainedMSTSelectionInput G T root capacity live) (i : Fin G.n) :
    (input.readOrder i).cost=4 :=readRetainedScalar_cost _ _ _

@[simp] theorem readFlag_spec (input : RetainedMSTSelectionInput G T root capacity live) (e : Fin G.m) :
    (input.readFlag e).val=true ↔e∈T.edges :=by rw [readFlag,readRetainedScalar_val];exact input.flags_spec e
@[simp] theorem readParentCode_spec (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (input.readParentCode v).val=(match (rootedOfTree T root).parent v with | none=>0 | some p=>p.val+1) :=by
  rw [readParentCode,readRetainedScalar_val];exact input.parentCode_spec v
@[simp] theorem readDepth_spec (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (input.readDepth v).val=(rootedOfTree T root).depth v :=by rw [readDepth,readRetainedScalar_val];exact input.depth_spec v

end RetainedMSTSelectionInput
end SSSP.Local
