import SSSP.Routing.RetainedRoutingMergeDepths

/-! Execute merge depth preprocessing and return the exact reader bundle over
its actual result. The value is never reconstructed by an untraced `.val`
shortcut; the full depth-preprocessing trace is retained. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeTreeSourceResult {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (F : RootedForest (2*r))
    (before : ScalarArena capacity) where
  allocation : RoutingDepthAllocation state.nodeCapacity before live
  source : RetainedTreeSource F
  size_eq : source.sizeWord=state.nodeCapacity
  parent_reader : source.readParent=state.readParentCode
  depth_reader : ∀i,source.readDepth i=allocation.readDepth (Fin.cast state.nodeCapacity_eq.symm i)

noncomputable def buildRoutingMergeTreeSource {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) (F : RootedForest (2*r))
    (sameParent : ∀i,F.parent i=reference.parent i)
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (space : before.cursor+3+state.nodeCapacity≤capacity) :
    Comp (RoutingMergeTreeSourceResult state F before) :=by
  let depths:=Comp.invoke fun _=>state.buildDepths reference core F sameParent increasing before bounded space
  have correct : ∀i,(depths.val.readDepth i).val=F.depth (Fin.cast state.nodeCapacity_eq i) :=
    state.buildDepths_correct reference core F sameParent increasing before bounded space
  let source:=routingForestDepthSource F state.nodeCapacity_eq state.readParentCode
    (state.readParentCode_forest reference core F sameParent) depths.val correct
  exact ⟨{allocation:=depths.val,source:=source,size_eq:=rfl,parent_reader:=rfl,depth_reader:=fun _=>rfl},depths.trace⟩

 theorem buildRoutingMergeTreeSource_cost {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) (F : RootedForest (2*r))
    (sameParent : ∀i,F.parent i=reference.parent i)
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (bounded : ∀span∈live,span.limit≤before.cursor)
    (space : before.cursor+3+state.nodeCapacity≤capacity) :
    (buildRoutingMergeTreeSource state reference core F sameParent increasing before bounded space).cost≤31*state.nodeCapacity+20 :=by
  have cost:=state.buildDepths_cost reference core F sameParent increasing before bounded space
  change (Comp.invoke fun _=>state.buildDepths reference core F sameParent increasing before bounded space).cost≤_
  rw [Comp.invoke_cost]
  omega

 theorem routingMergeTreeSource_parent_cost {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    {state : RoutingMergeColumns capacity r live} {F : RootedForest (2*r)} {before : ScalarArena capacity}
    (result : RoutingMergeTreeSourceResult state F before) (i : Fin (2*r)) :
    (result.source.readParent i).cost=4 :=by rw [result.parent_reader];exact state.readParentCode_cost i

 theorem routingMergeTreeSource_depth_cost {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    {state : RoutingMergeColumns capacity r live} {F : RootedForest (2*r)} {before : ScalarArena capacity}
    (result : RoutingMergeTreeSourceResult state F before) (i : Fin (2*r)) :
    (result.source.readDepth i).cost=4 :=by rw [result.depth_reader];exact result.allocation.readDepth_cost _

end SSSP.Routing
