import SSSP.Primitives.RetainedMSTIncidenceLoopCost
import SSSP.Primitives.RetainedMSTIncidenceLoopReference

/-! Wire the actual head read to the complete charged pointer scan. The
source-coherence argument is the erased correctness of the supplied incidence
constructor, not a runtime callback or operation-count assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedMSTScanFrame
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {Q : QuotientGraph G}
    {live : List (ScalarSpan capacity)} {input : RetainedMSTQuotient Q live}
    {visited : RetainedScalarArray capacity ℕ Q.H.n} {growth : ℕ} {current : Fin Q.H.n}

noncomputable def scanVertex (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (node_eq : nodes=Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (coherent : ∀handle∈buckets.chain (Fin.cast node_eq.symm current),
      incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    Comp (RetainedMSTScanFrame input visited growth current) :=by
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have coherentHead : ∀handle∈buckets.chainFrom head.val,incidenceSourceSpec count_eq handle=current :=by
    simpa only [head_eq,RetainedHandleBuckets.chain] using coherent
  let run:=Comp.invoke fun _=>scan buckets count_eq visited_owned growthCode code_eq atGrowth
    head.val bounded coherentHead frame
  exact ⟨run.val,head.trace++run.trace⟩

 theorem scanVertex_amortized (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (node_eq : nodes=Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (coherent : ∀handle∈buckets.chain (Fin.cast node_eq.symm current),
      incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    frontierWork (scanVertex buckets count_eq node_eq visited_owned growthCode code_eq atGrowth coherent frame)≤
      fibonacciHeapOverhead*(8*frame.state.heap.potential)+
        (2*initializableArrayOverhead+40*fibonacciHeapOverhead+45)*
          (buckets.chain (Fin.cast node_eq.symm current)).length+7 :=by
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have coherentHead : ∀handle∈buckets.chainFrom head.val,incidenceSourceSpec count_eq handle=current :=by
    simpa only [head_eq,RetainedHandleBuckets.chain] using coherent
  have bound:=scan_amortized buckets count_eq visited_owned growthCode code_eq atGrowth
    head.val bounded coherentHead frame
  have overhead : frontierWork
      (scanVertex buckets count_eq node_eq visited_owned growthCode code_eq atGrowth coherent frame)=
      5+frontierWork (scan buckets count_eq visited_owned growthCode code_eq atGrowth
        head.val bounded coherentHead frame) :=by
    simp only [scanVertex,frontierWork,Comp.cost,List.length_append]
    have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
    simp only [asCost,readRetainedScalar_cost,Comp.invoke_cost,Comp.invoke_val]
    dsimp only [head]
    omega
  rw [overhead]
  have chain_eq : buckets.chainFrom head.val=buckets.chain (Fin.cast node_eq.symm current) :=by
    rw [head_eq];rfl
  rw [chain_eq] at bound
  omega

 theorem scanVertex_reference (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (node_eq : nodes=Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (coherent : ∀handle∈buckets.chain (Fin.cast node_eq.symm current),
      incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current) :
    (scanVertex buckets count_eq node_eq visited_owned growthCode code_eq atGrowth coherent frame).val.state.reference=
      (scanIncEdges Q growth (mstOwnerView visited) current
        ((buckets.chain (Fin.cast node_eq.symm current)).map (incidenceEdgeSpec count_eq))
        frame.state.reference).val :=by
  let head:=readRetainedScalar buckets.heads buckets.heads_owned (Fin.cast node_eq.symm current)
  have head_eq : head.val=buckets.head (Fin.cast node_eq.symm current) :=readRetainedScalar_val _ _ _
  have bounded : head.val≤handles :=by rw [head_eq];exact buckets.head_le _
  have coherentHead : ∀handle∈buckets.chainFrom head.val,incidenceSourceSpec count_eq handle=current :=by
    simpa only [head_eq,RetainedHandleBuckets.chain] using coherent
  change (scan buckets count_eq visited_owned growthCode code_eq atGrowth
    head.val bounded coherentHead frame).val.state.reference=_
  rw [scan_reference,head_eq]
  rfl

 theorem scanVertex_complete_invariant (buckets : RetainedHandleBuckets capacity handles nodes live)
    (count_eq : handles=2*Q.H.m) (node_eq : nodes=Q.H.n)
    (visited_owned : ScalarArrayOwnership live visited)
    (growthCode : ℕ) (code_eq : growthCode=growth+1)
    (atGrowth : mstOwnerView visited current=some growth)
    (coherent : ∀handle∈buckets.chain (Fin.cast node_eq.symm current),
      incidenceSourceSpec count_eq handle=current)
    (frame : RetainedMSTScanFrame input visited growth current)
    (done : List (Fin Q.H.m)) (invariant : ScanInv Q growth (mstOwnerView visited) current done frame.state.reference) :
    ScanInv Q growth (mstOwnerView visited) current
      (((buckets.chain (Fin.cast node_eq.symm current)).map (incidenceEdgeSpec count_eq))++done)
      (scanVertex buckets count_eq node_eq visited_owned growthCode code_eq atGrowth coherent frame).val.state.reference :=by
  rw [scanVertex_reference]
  apply scanIncEdges_invariant Q growth (mstOwnerView visited) current atGrowth _ done _ _ invariant
  intro edge member
  obtain ⟨handle,belongs,rfl⟩:=List.mem_map.mp member
  exact incidence_source_incident count_eq handle current (coherent handle belongs)
end SSSP.Primitives.RetainedMSTScanFrame
