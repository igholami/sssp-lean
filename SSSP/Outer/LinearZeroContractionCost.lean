import SSSP.Outer.ZeroContraction

/-! The actual public zero contraction has linear work: shared zero-component
DFS/minima, source reachability, dense projection, and retained quotient edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildStoredZeroPartition_cost_linear (G : Multigraph) (s : Fin G.n) :
    (buildStoredZeroPartition G s).cost≤57*G.n+37*G.m+3 := by
  let reach:=multigraphBFS G s
  let zeros:=buildLinearStoredZeroComponents G
  let reps:=filterStoredVisited reach.val.visited zeros.val.representatives
  have hz:=buildLinearStoredZeroComponents_cost G
  have hb:=multigraphBFS_cost_le G s
  have hrlen : zeros.val.representatives.length≤G.n := by
    simpa only [Fintype.card_fin] using zeros.val.nodup.length_le_card
  have hplen : reps.val.length≤G.n := by
    rw [filterStoredVisited_val]
    exact (List.length_filter_le _ _).trans hrlen
  have hf : reps.cost≤3*G.n :=
    (filterStoredVisited_cost reach.val.visited zeros.val.representatives).trans (Nat.mul_le_mul_left 3 hrlen)
  have hp : ∀hnd : reps.val.Nodup,(packVertices reps.val hnd).cost≤6*G.n := by
    intro hnd
    rw [packVertices_cost]
    omega
  have hq : ∀(packed : PackedVertexData reps.val)
      (present : ∀v,reach.val.visited v=true → zeros.val.representative v∈reps.val),
      (buildStoredZeroProjection reach.val.visited zeros.val.representative reps.val packed present).cost≤6*G.n := by
    intro packed present
    exact buildStoredZeroProjection_cost reach.val.visited zeros.val.representative reps.val packed present
  have hnd : reps.val.Nodup := by
    rw [filterStoredVisited_val]
    exact zeros.val.nodup.filter _
  have hreach : ∀v,reach.val.visited v=true ↔ G.Reachable s v := (multigraphBFS_correct G s).1
  have hreps : ∀v,v∈reps.val ↔ zeros.val.representative v=v ∧ G.Reachable s v := by
    intro v
    rw [filterStoredVisited_val,List.mem_filter,zeros.val.member_iff,hreach]
  have hrep : ∀v,reach.val.visited v=true → zeros.val.representative v∈reps.val := by
    intro v hv
    apply (hreps _).mpr
    constructor
    · exact (zeros.val.member_iff _).mp (zeros.val.representative_mem v)
    · obtain ⟨p,_⟩ := exists_zero_walk_of_sameZeroComp G (zeros.val.related v)
      exact G.reachable_trans ((hreach v).mp hv) ⟨p⟩
  let packed:=packVertices reps.val hnd
  let projection:=buildStoredZeroProjection reach.val.visited zeros.val.representative reps.val packed.val hrep
  have hs : (buildStoredZeroPartition G s).cost=
      reach.cost+zeros.cost+reps.cost+packed.cost+projection.cost+1 := by
    unfold buildStoredZeroPartition
    dsimp only [reach,zeros,reps,packed,projection]
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton] <;> ring
  have hpBound:=hp hnd
  have hqBound:=hq packed.val hrep
  change zeros.cost≤34*G.n+27*G.m at hz
  change reach.cost≤8*G.n+10*G.m+2 at hb
  change packed.cost≤6*G.n at hpBound
  change projection.cost≤6*G.n at hqBound
  rw [hs]
  omega

 theorem buildStoredZeroContractionResult_cost_linear (G : Multigraph) (s : Fin G.n) :
    (buildStoredZeroContractionResult G s).cost≤58*G.n+60*G.m+3 := by
  let partition:=buildStoredZeroPartition G s
  let graph:=buildStoredZeroGraphData G partition.val
  have hp:=buildStoredZeroPartition_cost_linear G s
  have hg:=buildStoredZeroGraphData_cost G partition.val
  have hn:=partition.val.size_le
  change partition.cost≤57*G.n+37*G.m+3 at hp
  change graph.cost≤partition.val.size+23*G.m at hg
  simp only [buildStoredZeroContractionResult,Comp.cost,List.length_append]
  change partition.cost+graph.cost≤_
  omega

 theorem buildStoredZeroContraction_cost_linear (G : Multigraph) (s : Fin G.n) :
    (buildStoredZeroContraction G s).cost≤58*G.n+60*G.m+3 :=
  buildStoredZeroContractionResult_cost_linear G s

 theorem contractZeroComponents_cost_linear (G : Multigraph) (s : Fin G.n) :
    (contractZeroComponents G s).cost≤60*(G.n+G.m)+3 := by
  have h:=buildStoredZeroContraction_cost_linear G s
  change (contractZeroComponents G s).cost≤58*G.n+60*G.m+3 at h
  omega

 theorem contractZeroComponents_cost_linear_real (G : Multigraph) (s : Fin G.n) :
    ((contractZeroComponents G s).cost:ℝ)≤60*((G.n:ℝ)+(G.m:ℝ))+3 := by
  exact_mod_cast contractZeroComponents_cost_linear G s
end SSSP.Outer
