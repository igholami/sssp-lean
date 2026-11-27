import SSSP.Routing.StoredSampleKruskal
import SSSP.Routing.StoredSampleMergeInit
import SSSP.Primitives.SearchSelect

/-! The merge forest consumes actual record-selected parents and copied weights.
Its selected record stream is retained for the quotient contraction cursor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def sampleAssignmentPairs (G : PivotGraph) (assigned : List (ℕ × SampledEdgeRecord G)) :
    List (ℕ × Fin G.t × Fin G.t) := assigned.map fun item =>(item.1,item.2.source,item.2.target)

private def MergeStateIncreasing {t : ℕ} (state : KruskalState t) : Prop :=
  ∀x p,state.parent x=some p → x.val<p.val

private noncomputable def buildStoredMergeState {t : ℕ} (state : KruskalState t)
    (increasing : MergeStateIncreasing state) : Comp (MergeForestData t) :=
  Comp.bind (rootedForestOfIncParent state.parent increasing) fun forest =>
  Comp.bind (reverseComp state.forestRev) fun edges =>
    Comp.pure ⟨forest,state.mergeWeight,state.mergeBand,state.nextNode,edges⟩

private theorem storedMergeState_congr {t : ℕ} (left right : KruskalState t)
    (hl : MergeStateIncreasing left) (hr : MergeStateIncreasing right) (same : left=right) :
    buildStoredMergeState left hl=buildStoredMergeState right hr := by
  cases same
  rfl

 theorem storedSampleKruskal_parent_inc (G : PivotGraph) (S : SampleGraph G.t)
    (assigned : List (ℕ × SampledEdgeRecord G))
    (weights : ∀item∈assigned,item.2.weight=S.w s(item.2.source,item.2.target))
    (perm : ((sampleAssignmentPairs G assigned).map Prod.snd).Perm S.edgeList)
    (sorted : (sampleAssignmentPairs G assigned).Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2))) :
    MergeStateIncreasing (storedSampleKruskal G (kruskalInit G.t) [] assigned).val.1 := by
  have same := storedSampleKruskal_reference G S.w assigned (kruskalInit G.t) [] weights
  have old : MergeStateIncreasing (kruskalLoop S.w (kruskalInit G.t) (sampleAssignmentPairs G assigned)).val :=
    kruskalLoop_parent_inc S (sampleAssignmentPairs G assigned) perm sorted
  exact same.symm ▸ old

structure StoredSampleMergeForest (G : PivotGraph) (S : SampleGraph G.t)
    (assigned : List (ℕ × SampledEdgeRecord G))
    (perm : ((sampleAssignmentPairs G assigned).map Prod.snd).Perm S.edgeList)
    (sorted : (sampleAssignmentPairs G assigned).Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2))) where
  data : MergeForestData G.t
  selected : List (SampledEdgeRecord G)
  data_eq : data=(buildMergeForest S (sampleAssignmentPairs G assigned) perm sorted).val
  selected_pairs : selected.map (fun e =>(e.source,e.target))=data.forestEdges
  selected_weights : ∀e∈selected,e.weight=S.w s(e.source,e.target)

noncomputable def buildStoredSampleMergeForest (G : PivotGraph) (S : SampleGraph G.t)
    (assigned : List (ℕ × SampledEdgeRecord G))
    (weights : ∀item∈assigned,item.2.weight=S.w s(item.2.source,item.2.target))
    (perm : ((sampleAssignmentPairs G assigned).map Prod.snd).Perm S.edgeList)
    (sorted : (sampleAssignmentPairs G assigned).Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2))) :
    Comp (StoredSampleMergeForest G S assigned perm sorted) := by
  let initial := buildStoredSampleMergeInit G.t
  let run := storedSampleKruskal G initial.val.val [] assigned
  have runSame : run=storedSampleKruskal G (kruskalInit G.t) [] assigned :=
    congrArg (fun state =>storedSampleKruskal G state [] assigned) initial.val.property
  have increasing : MergeStateIncreasing run.val.1 := by
    rw [runSame]
    exact storedSampleKruskal_parent_inc G S assigned weights perm sorted
  let data := buildStoredMergeState run.val.1 increasing
  let selected := reverseComp run.val.2
  have same : run.val.1=(kruskalLoop S.w (kruskalInit G.t) (sampleAssignmentPairs G assigned)).val :=
    (congrArg (fun run : Comp (KruskalState G.t × List (SampledEdgeRecord G)) =>run.val.1) runSame).trans
      (storedSampleKruskal_reference G S.w assigned (kruskalInit G.t) [] weights)
  have oldIncreasing : MergeStateIncreasing
      (kruskalLoop S.w (kruskalInit G.t) (sampleAssignmentPairs G assigned)).val :=
    kruskalLoop_parent_inc S (sampleAssignmentPairs G assigned) perm sorted
  have dataSame : data.val=(buildMergeForest S (sampleAssignmentPairs G assigned) perm sorted).val := by
    calc
      data.val=(buildStoredMergeState _ oldIncreasing).val :=
        congrArg Comp.val (storedMergeState_congr _ _ increasing oldIncreasing same)
      _ = _ := rfl
  have pairs : selected.val.map (fun e =>(e.source,e.target))=data.val.forestEdges := by
    change run.val.2.reverse.map (fun e =>(e.source,e.target))=run.val.1.forestRev.reverse
    have initiallyEmpty : ([] : List (SampledEdgeRecord G)).map (fun e =>(e.source,e.target))=
        initial.val.val.forestRev := by rw [initial.val.property];rfl
    simpa only [List.map_reverse] using congrArg List.reverse
      (storedSampleKruskal_selected G assigned initial.val.val [] initiallyEmpty)
  have selectedWeights : ∀e∈selected.val,e.weight=S.w s(e.source,e.target) := by
    intro e member
    change e∈run.val.2.reverse at member
    exact storedSampleKruskal_all G assigned initial.val.val []
      (fun e =>e.weight=S.w s(e.source,e.target)) (by simp) weights e (List.mem_reverse.mp member)
  exact ⟨⟨data.val,selected.val,dataSame,pairs,selectedWeights⟩,
    initial.trace++run.trace++data.trace++selected.trace⟩

 theorem buildStoredSampleMergeForest_cost (G : PivotGraph) (S : SampleGraph G.t)
    (assigned : List (ℕ × SampledEdgeRecord G))
    (weights : ∀item∈assigned,item.2.weight=S.w s(item.2.source,item.2.target))
    (perm : ((sampleAssignmentPairs G assigned).map Prod.snd).Perm S.edgeList)
    (sorted : (sampleAssignmentPairs G assigned).Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2))) :
    (buildStoredSampleMergeForest G S assigned weights perm sorted).cost≤
      22*S.E.card+27*G.t+2*G.t*Nat.clog 2 (G.t+1)+1 := by
  let initial :=buildStoredSampleMergeInit G.t
  let run :=storedSampleKruskal G initial.val.val [] assigned
  let oldRun :=kruskalLoop S.w (kruskalInit G.t) (sampleAssignmentPairs G assigned)
  have runEq : run=storedSampleKruskal G (kruskalInit G.t) [] assigned :=
    congrArg (fun state =>storedSampleKruskal G state [] assigned) initial.val.property
  have stateEq : run.val.1=oldRun.val := by
    rw [runEq]
    exact storedSampleKruskal_reference G S.w assigned (kruskalInit G.t) [] weights
  have inc : MergeStateIncreasing run.val.1 := by
    rw [runEq]
    exact storedSampleKruskal_parent_inc G S assigned weights perm sorted
  have oldInc : MergeStateIncreasing oldRun.val :=kruskalLoop_parent_inc S (sampleAssignmentPairs G assigned) perm sorted
  let core :=buildStoredMergeState run.val.1 inc
  let oldCore :=buildStoredMergeState oldRun.val oldInc
  have cores : core=oldCore :=storedMergeState_congr _ _ inc oldInc stateEq
  have specification :=buildMergeForest_spec S (sampleAssignmentPairs G assigned) perm sorted
  have oldBound :=specification.2.2.2.2.2.2
  have forestBound :=specification.2.2.2.2.1
  have count : assigned.length=S.E.card := by
    have length:=perm.length_eq
    simpa only [sampleAssignmentPairs,List.length_map,S.edgeList_length] using length
  have loopBound :=storedSampleKruskal_cost G S.w assigned (kruskalInit G.t) [] weights
  rw [←runEq] at loopBound
  change run.cost≤oldRun.cost+8*assigned.length at loopBound
  have selectedPairs : (run.val.2.map fun e =>(e.source,e.target))=run.val.1.forestRev :=
    storedSampleKruskal_selected G assigned initial.val.val [] (by rw [initial.val.property];rfl)
  have selectedLength : run.val.2.length=oldRun.val.forestRev.length := by
    have length:=congrArg List.length selectedPairs
    simpa only [List.length_map,stateEq] using length
  have forestLength : oldRun.val.forestRev.length≤G.t := by
    change oldRun.val.forestRev.reverse.length≤G.t at forestBound
    simpa only [List.length_reverse] using forestBound
  have oldCost : (buildMergeForest S (sampleAssignmentPairs G assigned) perm sorted).cost=
      4*G.t+oldRun.cost+oldCore.cost := by
    simp only [oldCore,buildMergeForest,buildStoredMergeState,Comp.bind_cost',Comp.pure_cost,Comp.emitN_cost,reverseComp,Nat.add_zero,Nat.add_assoc]
    rfl
  have actualCost : (buildStoredSampleMergeForest G S assigned weights perm sorted).cost=
      initial.cost+run.cost+core.cost+run.val.2.length := by
    simp only [buildStoredSampleMergeForest,Comp.cost,List.length_append,reverseComp,Comp.emitN,List.length_replicate]
    rfl
  have initialCost : initial.cost=17*G.t+1 :=buildStoredSampleMergeInit_cost G.t
  rw [actualCost,initialCost,cores,selectedLength]
  rw [oldCost] at oldBound
  rw [count] at loopBound
  omega

end SSSP.Routing
