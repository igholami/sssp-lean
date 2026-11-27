import SSSP.Local.LocalBlockSweep
import SSSP.Local.LocalQuotientConstruction
import SSSP.Local.LocalStarSeeds

/-! Local incoming/outgoing bottleneck values from actual weighted graphs,
quotient orders, endpoint seed arrays and MST block closures. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n)
  (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ z, block z = P.blockOf z)
  (arcs : List (RadialArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
  (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)

noncomputable def buildLocalIncomingStarValues : Comp (Fin n → WithTop ℝ) :=
  let graphRun := buildRadialMacroFreeGraph P index arcs
  let quotientRun := buildLocalQuotient P block arcs false
  let orderRun := topoSortDAG quotientRun.val (buildLocalQuotient_isDAG P block hblock arcs harcs)
  let seedRun := buildLocalIncomingStarSeeds P index
  let blocks := radialStoredEmbeddedTreeBlock P index arcs harcs block hblock trees htrees
  let sweepRun := runTreeBlockSweep graphRun.val (fun i => block (index.symm i)) blocks orderRun.val seedRun.val
  ⟨sweepRun.val,graphRun.trace ++ quotientRun.trace ++ orderRun.trace ++ seedRun.trace ++ sweepRun.trace⟩

noncomputable def buildLocalOutgoingStarValues : Comp (Fin n → WithTop ℝ) :=
  let graphRun := buildRadialReverseMacroFreeGraph P index arcs
  let quotientRun := buildLocalQuotient P block arcs true
  let orderRun := topoSortDAG quotientRun.val (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)
  let seedRun := buildLocalOutgoingStarSeeds P index
  let blocks := radialStoredReverseEmbeddedTreeBlock P index arcs harcs block hblock trees htrees
  let sweepRun := runTreeBlockSweep graphRun.val (fun i => block (index.symm i)) blocks orderRun.val seedRun.val
  ⟨sweepRun.val,graphRun.trace ++ quotientRun.trace ++ orderRun.trace ++ seedRun.trace ++ sweepRun.trace⟩

include hblock harcs in
 theorem localForwardCross_topo (u v : Fin n) (w : ℝ)
    (he : (v,w) ∈ (radialMacroFreeGraph P index arcs).adj u)
    (hne : block (index.symm u) ≠ block (index.symm v)) :
    block (index.symm v) ∈ (buildLocalQuotient P block arcs false).val.adj (block (index.symm u)) := by
  have he' := (radialMacroFreeGraph_mem P index arcs harcs (index.symm u) (index.symm v) w).mp
    (Eq.mpr (congrArg₂ (fun (a b : Fin n) => (b,w) ∈ (radialMacroFreeGraph P index arcs).adj a)
      (index.apply_symm_apply u) (index.apply_symm_apply v)) he)
  obtain ⟨k,hk,hfree,hw⟩ := he'
  apply (buildLocalQuotient_adj P block hblock arcs harcs _ _).mpr
  exact (P.mem_blockQuotient_adj_iff _ _).mpr
    ⟨hne,_,_,k,(hblock _).symm,(hblock _).symm,hk,hfree⟩

include hblock harcs in
 theorem localReverseCross_topo (u v : Fin n) (w : ℝ)
    (he : (v,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj u)
    (hne : block (index.symm u) ≠ block (index.symm v)) :
    block (index.symm v) ∈ (buildLocalQuotient P block arcs true).val.adj (block (index.symm u)) := by
  have he' := (radialReverseMacroFreeGraph_mem P index arcs harcs (index.symm u) (index.symm v) w).mp
    (Eq.mpr (congrArg₂ (fun (a b : Fin n) => (b,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj a)
      (index.apply_symm_apply u) (index.apply_symm_apply v)) he)
  obtain ⟨k,hk,hfree,hw⟩ := he'
  apply (buildLocalReverseQuotient_adj P block hblock arcs harcs _ _).mpr
  exact (P.mem_blockQuotient_adj_iff _ _).mpr
    ⟨hne.symm,_,_,k,(hblock _).symm,(hblock _).symm,hk,hfree⟩

set_option maxHeartbeats 1000000 in
 theorem buildLocalIncomingStarValues_spec :
    ∀ v lo, lo ≤ (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).val v ↔
      ∀ s (p : (radialMacroFreeGraph P index arcs).Walk s v),
        lo ≤ carryBottleneck p ((buildLocalIncomingStarSeeds P index).val s) := by
  let Q := (buildLocalQuotient P block arcs false).val
  let order := (topoSortDAG Q (buildLocalQuotient_isDAG P block hblock arcs harcs)).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct Q (buildLocalQuotient_isDAG P block hblock arcs harcs)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply runTreeBlockSweep_correct (radialMacroFreeGraph P index arcs)
    (fun i => block (index.symm i))
    (radialStoredEmbeddedTreeBlock P index arcs harcs block hblock trees htrees)
    (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) _ (localIncomingStarSeeds_nonneg P index)
  intro u v w he hne
  exact htop _ _ (localForwardCross_topo P index block hblock arcs harcs u v w he hne)

set_option maxHeartbeats 1000000 in
 theorem buildLocalOutgoingStarValues_spec :
    ∀ v lo, lo ≤ (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).val v ↔
      ∀ s (p : (radialReverseMacroFreeGraph P index arcs).Walk s v),
        lo ≤ carryBottleneck p ((buildLocalOutgoingStarSeeds P index).val s) := by
  let Q := (buildLocalQuotient P block arcs true).val
  let order := (topoSortDAG Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct Q (buildLocalReverseQuotient_isDAG P block hblock arcs harcs)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply runTreeBlockSweep_correct (radialReverseMacroFreeGraph P index arcs)
    (fun i => block (index.symm i))
    (radialStoredReverseEmbeddedTreeBlock P index arcs harcs block hblock trees htrees)
    (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) _ (localOutgoingStarSeeds_nonneg P index)
  intro u v w he hne
  exact htop _ _ (localReverseCross_topo P index block hblock arcs harcs u v w he hne)

end SSSP.Local
