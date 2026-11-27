import SSSP.Routing.RetainedRoutingForestSource
import SSSP.Routing.RetainedRoutingMergeCore

/-! Direct retained merge-parent column→actual depth column adapter. The
computed nodeCapacity register controls preprocessing; semantic forest fields
occur only in erased certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingMergeColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

 def readParentCode (state : RoutingMergeColumns capacity r live) (i : Fin (2*r)) : Comp ℕ :=
  readRetainedScalar state.parentCode state.parentOwned i

 theorem readParentCode_cost (state : RoutingMergeColumns capacity r live) (i : Fin (2*r)) :
    (state.readParentCode i).cost=4 :=readRetainedScalar_cost _ _ _

 theorem readParentCode_forest (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) (F : RootedForest (2*r))
    (sameParent : ∀i,F.parent i=reference.parent i) (i : Fin (2*r)) :
    (state.readParentCode i).val=encodedTreeParent (F.parent i) :=by
  rw [readParentCode,readRetainedScalar_val,core.parent,sameParent]
  cases reference.parent i <;> rfl

@[inline] noncomputable def buildDepths (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (F : RootedForest (2*r)) (sameParent : ∀i,F.parent i=reference.parent i)
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (space : before.cursor+3+state.nodeCapacity≤capacity) :
    Comp (RoutingDepthAllocation state.nodeCapacity before live) :=
  buildRoutingForestDepths F state.readParentCode state.nodeCapacity state.nodeCapacity_eq
    (state.readParentCode_forest reference core F sameParent) increasing before live bounded state.parentOwned.2 space

 theorem buildDepths_cost (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (F : RootedForest (2*r)) (sameParent : ∀i,F.parent i=reference.parent i)
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (space : before.cursor+3+state.nodeCapacity≤capacity) :
    (state.buildDepths reference core F sameParent increasing before bounded space).cost≤31*state.nodeCapacity+19 :=
  buildRoutingForestDepths_cost F state.readParentCode state.nodeCapacity state.nodeCapacity_eq
    (state.readParentCode_forest reference core F sameParent) increasing before live bounded state.parentOwned.2 space
    4 (fun i=>le_of_eq (state.readParentCode_cost i))

 theorem buildDepths_correct (state : RoutingMergeColumns capacity r live)
    (reference : KruskalState r) (core : RoutingMergeCoreRefines state reference)
    (F : RootedForest (2*r)) (sameParent : ∀i,F.parent i=reference.parent i)
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (space : before.cursor+3+state.nodeCapacity≤capacity) (i : Fin state.nodeCapacity) :
    ((state.buildDepths reference core F sameParent increasing before bounded space).val.readDepth i).val=
      F.depth (Fin.cast state.nodeCapacity_eq i) :=
  buildRoutingForestDepths_correct F state.readParentCode state.nodeCapacity state.nodeCapacity_eq
    (state.readParentCode_forest reference core F sameParent) increasing before live bounded state.parentOwned.2 space i

end RoutingMergeColumns
end SSSP.Routing
