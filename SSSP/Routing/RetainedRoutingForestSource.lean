import SSSP.Routing.RetainedRoutingForestDepthSpec

/-! Actual cached-size parent→depth preprocessing and its direct forest reader
bundle. Forest functions are used only in erased equations. The caller retains
the returned current depth column in the same ambient arena as the parents. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

@[inline] noncomputable def buildRoutingForestDepths {capacity n : ℕ} (F : RootedForest n)
    (readParent : Fin n→Comp ℕ) (sizeWord : ℕ) (sizeEq : sizeWord=n)
    (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+sizeWord≤capacity) : Comp (RoutingDepthAllocation sizeWord before live) :=
  buildRoutingDepths sizeWord (routingSizedParent readParent sizeEq)
    (routingSizedParent_valid F readParent sizeEq parentEq increasing) before live bounded disjoint space

 theorem buildRoutingForestDepths_cost {capacity n : ℕ} (F : RootedForest n)
    (readParent : Fin n→Comp ℕ) (sizeWord : ℕ) (sizeEq : sizeWord=n)
    (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+sizeWord≤capacity) (B : ℕ) (body : ∀i,(readParent i).cost≤B) :
    (buildRoutingForestDepths F readParent sizeWord sizeEq parentEq increasing before live bounded disjoint space).cost≤
      (B+27)*sizeWord+19 :=
  buildRoutingDepths_cost sizeWord (routingSizedParent readParent sizeEq)
    (routingSizedParent_valid F readParent sizeEq parentEq increasing) before live bounded disjoint space B
    (fun i=>body (Fin.cast sizeEq i))

 theorem buildRoutingForestDepths_correct {capacity n : ℕ} (F : RootedForest n)
    (readParent : Fin n→Comp ℕ) (sizeWord : ℕ) (sizeEq : sizeWord=n)
    (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (increasing : ∀i p,F.parent i=some p →i.val<p.val)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+3+sizeWord≤capacity) (i : Fin sizeWord) :
    ((buildRoutingForestDepths F readParent sizeWord sizeEq parentEq increasing before live bounded disjoint space).val.readDepth i).val=
      F.depth (Fin.cast sizeEq i) :=by
  rw [RoutingDepthAllocation.readDepth_val]
  exact buildRoutingDepths_correct sizeWord (routingSizedParent readParent sizeEq)
    (routingSizedParent_valid F readParent sizeEq parentEq increasing) (fun i=>F.depth (Fin.cast sizeEq i))
    (routingSizedParent_root F readParent sizeEq parentEq)
    (routingSizedParent_parent F readParent sizeEq parentEq) before live bounded disjoint space i

/-- A fixed reader view of actual parent and computed depth columns. -/
 def routingForestDepthSource {capacity n sizeWord : ℕ} (F : RootedForest n)
    (sizeEq : sizeWord=n) (readParent : Fin n→Comp ℕ)
    (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (result : RoutingDepthAllocation sizeWord before live)
    (correct : ∀i,(result.readDepth i).val=F.depth (Fin.cast sizeEq i)) : RetainedTreeSource F where
  sizeWord:=sizeWord
  size_eq:=sizeEq
  readParent:=readParent
  parent_eq:=parentEq
  readDepth:=fun i=>result.readDepth (Fin.cast sizeEq.symm i)
  depth_eq:=by
    intro i
    have back : Fin.cast sizeEq (Fin.cast sizeEq.symm i)=i :=Fin.ext rfl
    exact (correct (Fin.cast sizeEq.symm i)).trans (congrArg F.depth back)

 theorem routingForestDepthSource_depth_cost {capacity n sizeWord : ℕ} (F : RootedForest n)
    (sizeEq : sizeWord=n) (readParent : Fin n→Comp ℕ)
    (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}
    (result : RoutingDepthAllocation sizeWord before live)
    (correct : ∀i,(result.readDepth i).val=F.depth (Fin.cast sizeEq i)) (i : Fin n) :
    ((routingForestDepthSource F sizeEq readParent parentEq result correct).readDepth i).cost=4 :=
  result.readDepth_cost _

end SSSP.Routing
