import SSSP.Outer.OuterGraftedGlobalThresholds
import SSSP.Outer.OuterGlobalActiveBoundarySCC

/-! Raw strict and doubled upper SCC semantics of actual final global
boundaries, localized to their proved active components. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_active_global_strict_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N),
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i)
        ((outerStateEquiv D cert hmst).symm s) →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
        (parts.part (index ((outerStateEquiv D cert hmst).symm s)))
        (parts.part (index ((outerStateEquiv D cert hmst).symm t)))<(p.support.grid.base i : WithTop ℝ) ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<p.support.grid.base i) s t) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N),_ → _
  intro out i s t active
  have hgraft := outerGraftedForest_active_global_thresholds threshold hthreshold cuts hcuts out i
    ((outerStateEquiv D cert hmst).symm s)
    (parts.part (index ((outerStateEquiv D cert hmst).symm s)))
    (parts.part (index ((outerStateEquiv D cert hmst).symm t))) rfl active
  apply hgraft.1.trans
  exact outerGlobalClassForest_active_strict_scc global.terminals threshold hthreshold cuts hcuts hcomplete i s t active

theorem outerGraftedForest_active_global_weak_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N),
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i)
        ((outerStateEquiv D cert hmst).symm s) →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
        (parts.part (index ((outerStateEquiv D cert hmst).symm s)))
        (parts.part (index ((outerStateEquiv D cert hmst).symm t)))≤(p.support.grid.base i : WithTop ℝ) ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<2*p.support.grid.base i) s t) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N),_ → _
  intro out i s t active
  have hgraft := outerGraftedForest_active_global_thresholds threshold hthreshold cuts hcuts out i
    ((outerStateEquiv D cert hmst).symm s)
    (parts.part (index ((outerStateEquiv D cert hmst).symm s)))
    (parts.part (index ((outerStateEquiv D cert hmst).symm t))) rfl active
  apply hgraft.2.trans
  exact outerGlobalClassForest_active_weak_scc global.terminals threshold hthreshold cuts hcuts hcomplete i s t active

end SSSP.Outer
