import SSSP.Local.LocalBlockSweep
import SSSP.Local.RuntimeReverseQuotient
import SSSP.Local.LocalStarSeeds

/-! Local incoming/outgoing bottleneck values from actual weighted graphs,
quotient orders, endpoint seed arrays and MST block closures. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P))
  (harcs : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)
  (forwardBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))
  (reverseBlocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))
local notation "block" => (fun z : StateVertex P=>partition.stateBlock (index z))

noncomputable def buildRuntimeIncomingStarValues : Comp (Fin n → WithTop ℝ) :=
  let graphRun := buildRadialMacroFreeGraph P index arcs
  let quotientRun := buildRuntimeQuotient P index partition arcs
  let orderRun := topoSortDAG quotientRun.val (runtimeQuotient_isDAG P index partition arcs harcs)
  let seedRun := buildLocalIncomingStarSeeds P index
  let blocks := forwardBlocks
  let sweepRun := runTreeBlockSweep graphRun.val partition.stateBlock blocks orderRun.val seedRun.val
  ⟨sweepRun.val,graphRun.trace ++ quotientRun.trace ++ orderRun.trace ++ seedRun.trace ++ sweepRun.trace⟩

noncomputable def buildRuntimeOutgoingStarValues : Comp (Fin n → WithTop ℝ) :=
  let graphRun := buildRadialReverseMacroFreeGraph P index arcs
  let quotientRun := buildRuntimeReverseQuotient P index partition arcs
  let orderRun := topoSortDAG quotientRun.val (runtimeReverseQuotient_isDAG P index partition arcs harcs)
  let seedRun := buildLocalOutgoingStarSeeds P index
  let blocks := reverseBlocks
  let sweepRun := runTreeBlockSweep graphRun.val partition.stateBlock blocks orderRun.val seedRun.val
  ⟨sweepRun.val,graphRun.trace ++ quotientRun.trace ++ orderRun.trace ++ seedRun.trace ++ sweepRun.trace⟩

include harcs in
 theorem runtimeForwardCross_topo (u v : Fin n) (w : ℝ)
    (he : (v,w)∈(radialMacroFreeGraph P index arcs).adj u)
    (hne : partition.stateBlock u≠partition.stateBlock v) :
    partition.stateBlock v∈(buildRuntimeQuotient P index partition arcs).val.adj (partition.stateBlock u) := by
  have he' := (radialMacroFreeGraph_mem P index arcs harcs (index.symm u) (index.symm v) w).mp
    (Eq.mpr (congrArg₂ (fun (a b : Fin n)=>(b,w)∈(radialMacroFreeGraph P index arcs).adj a)
      (index.apply_symm_apply u) (index.apply_symm_apply v)) he)
  obtain ⟨kind,hkind,hfree,_⟩ := he'
  change partition.stateBlock v∈(buildDirectedAdjacency
    (fun r : RadialArcRecord P=>block r.1) (fun r=>block r.2.1)
      (filterLocalQuotientArcs P block arcs).val).val (partition.stateBlock u)
  rw [buildDirectedAdjacency_mem,filterLocalQuotientArcs_val]
  refine ⟨(index.symm u,index.symm v,kind),List.mem_filter.mpr ⟨(harcs _ _ _).mpr hkind,?_⟩,?_,?_⟩
  · apply decide_eq_true
    simpa only [index.apply_symm_apply] using And.intro hfree hne
  · exact congrArg partition.stateBlock (index.apply_symm_apply u)
  · exact congrArg partition.stateBlock (index.apply_symm_apply v)

include harcs in
 theorem runtimeReverseCross_topo (u v : Fin n) (w : ℝ)
    (he : (v,w)∈(radialReverseMacroFreeGraph P index arcs).adj u)
    (hne : partition.stateBlock u≠partition.stateBlock v) :
    partition.stateBlock v∈(buildRuntimeReverseQuotient P index partition arcs).val.adj (partition.stateBlock u) := by
  apply (runtimeReverseQuotient_adj P index partition arcs _ _).mpr
  apply runtimeForwardCross_topo P index partition arcs harcs v u w
  · exact (radialReverseMacroFreeGraph_transpose P index arcs harcs u v w).mp he
  · exact hne.symm

set_option maxHeartbeats 1000000 in
 theorem buildRuntimeIncomingStarValues_spec :
    ∀ v lo, lo ≤ (buildRuntimeIncomingStarValues P index partition arcs harcs forwardBlocks).val v ↔
      ∀ s (p : (radialMacroFreeGraph P index arcs).Walk s v),
        lo ≤ carryBottleneck p ((buildLocalIncomingStarSeeds P index).val s) := by
  let Q := (buildRuntimeQuotient P index partition arcs).val
  let order := (topoSortDAG Q (runtimeQuotient_isDAG P index partition arcs harcs)).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct Q (runtimeQuotient_isDAG P index partition arcs harcs)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply runTreeBlockSweep_correct (radialMacroFreeGraph P index arcs)
    partition.stateBlock
    (forwardBlocks)
    (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) _ (localIncomingStarSeeds_nonneg P index)
  intro u v w he hne
  exact htop _ _ (runtimeForwardCross_topo P index partition arcs harcs u v w he hne)

set_option maxHeartbeats 1000000 in
 theorem buildRuntimeOutgoingStarValues_spec :
    ∀ v lo, lo ≤ (buildRuntimeOutgoingStarValues P index partition arcs harcs reverseBlocks).val v ↔
      ∀ s (p : (radialReverseMacroFreeGraph P index arcs).Walk s v),
        lo ≤ carryBottleneck p ((buildLocalOutgoingStarSeeds P index).val s) := by
  let Q := (buildRuntimeReverseQuotient P index partition arcs).val
  let order := (topoSortDAG Q (runtimeReverseQuotient_isDAG P index partition arcs harcs)).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct Q (runtimeReverseQuotient_isDAG P index partition arcs harcs)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply runTreeBlockSweep_correct (radialReverseMacroFreeGraph P index arcs)
    partition.stateBlock
    (reverseBlocks)
    (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) _ (localOutgoingStarSeeds_nonneg P index)
  intro u v w he hne
  exact htop _ _ (runtimeReverseCross_topo P index partition arcs harcs u v w he hne)

end SSSP.Local
