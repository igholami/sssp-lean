import SSSP.Primitives.RetainedIncidenceAccess
import SSSP.Primitives.RetainedBucketCorrectness
import SSSP.Primitives.HandleBucketViews

/-! Erased graph meaning of the actual incidence chains. Each endpoint list
contains precisely the handles whose decoded source is that vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def incidenceSourceSpec {G : Multigraph} {count : ℕ} (same : count=2*G.m) (handle : Fin count) : Fin G.n :=
  if incidenceForwardSpec handle.val then G.u (incidenceEdgeSpec same handle) else G.v (incidenceEdgeSpec same handle)

def incidenceTargetSpec {G : Multigraph} {count : ℕ} (same : count=2*G.m) (handle : Fin count) : Fin G.n :=
  if incidenceForwardSpec handle.val then G.v (incidenceEdgeSpec same handle) else G.u (incidenceEdgeSpec same handle)

theorem buildRetainedIncidences_chain {capacity : ℕ} {G : Multigraph}
    {live : List (ScalarSpan capacity)} (input : ReadonlyGraphInput capacity G live)
    (space : input.arena.cursor+3+G.n+3+2*G.m≤capacity) (vertex : Fin G.n) :
    let output:=(buildRetainedIncidences input space).val
    output.buckets.chain (Fin.cast output.nodeCount_eq.symm vertex)=
      (List.finRange output.handleCountWord).filter
        (fun handle=>decide (incidenceSourceSpec output.handleCount_eq handle=vertex)) :=by
  dsimp only
  let nodes:=input.readNodeCount
  let edges:=input.readEdgeCount
  let count:=Comp.wordAdd edges.val edges.val
  have nodeEq : nodes.val=G.n :=input.readNodeCount_val
  have countEq : count.val=2*G.m :=by simp only [count,Comp.wordAdd_val,edges,input.readEdgeCount_val,two_mul]
  let allocation:=allocateRetainedBuckets count.val nodes.val input.arena live input.bounded input.disjoint
    (by rw [nodeEq,countEq];exact space)
  let borrowed:=input.extendBuckets allocation.val
  let reader:=retainedIncidenceKey borrowed nodes.val nodeEq countEq
  have stored:=allocation.val.built_chain reader (Fin.cast nodeEq.symm vertex)
  have viewEq : (buildRetainedIncidences input space).val.buckets.chain
      (Fin.cast (buildRetainedIncidences input space).val.nodeCount_eq.symm vertex)=
      (RetainedHandleBuckets.build reader count.val (le_refl _) allocation.val.buckets allocation.val.headsAbove).val.chain
        (Fin.cast nodeEq.symm vertex) :=by
    apply RetainedHandleBuckets.chain_congr
    · intro key;rfl
    · intro handle;rfl
  rw [viewEq,stored]
  congr 1
  funext handle
  change decide (Fin.cast nodeEq.symm (readRetainedIncidenceSource borrowed countEq handle).val=
      Fin.cast nodeEq.symm vertex)=_
  rw [readRetainedIncidenceSource_val]
  simp only [incidenceSourceSpec,Fin.ext_iff,Fin.val_cast]
end SSSP.Primitives
