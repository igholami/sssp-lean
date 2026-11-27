import SSSP.Outer.OuterGraftedInnerThresholds
import SSSP.Outer.OuterInnerStrictSCC
import SSSP.Outer.OuterInnerWeakSCC
import SSSP.Outer.OuterPrunedInnerOrder

/-! Original graph SCC semantics at inner boundaries of the actual final
expanded, height-suppressed, terminal-pruned outer forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalClassForest buildOuterInnerForest buildOuterPrunedInnerForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_inner_strict_scc :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees),
      boundary∈(buildOuterInnerForest p index parts global.terminals.trees).val.stream.events →
      ∀(ox : StateVertex (outerRadialParams D cert hmst)),
        (outerRadialParams D cert hmst).blockOf ox=boundary.original.1 →
      ∀s t : Fin (outerStateGraph D cert hmst).N,(outerStateEquiv D cert hmst).symm s=.ord ox →
        (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
          (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))<
            (boundary.lower : WithTop ℝ) ↔
          StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<boundary.lower) s t) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees),_
  intro out boundary hb ox hxB s t hs
  let u := parts.part (index (.ord ox))
  let v := parts.part (index ((outerStateEquiv D cert hmst).symm t))
  have hgraft := outerGraftedForest_inner_thresholds threshold hthreshold cuts hcuts out boundary ox hxB u v rfl
  apply hgraft.1.trans
  have hp := OuterPrunedInnerForest.bottleneck p index parts global.terminals.trees out.inner u v
  have hsource : out.inner.source=(buildOuterInnerForest p index parts global.terminals.trees).val := by
    rw [out.inner_eq]
    exact buildOuterPrunedInnerForest_source global.terminals
  rw [hp,hsource]
  exact outerInnerForest_strict_scc global.terminals boundary hb ox hxB s t hs

theorem outerGraftedForest_inner_weak_scc :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees),
      boundary∈(buildOuterInnerForest p index parts global.terminals.trees).val.stream.events →
      ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧ (∀w,P w → w≤2*boundary.lower) ∧
      ∀(ox : StateVertex (outerRadialParams D cert hmst)),
        (outerRadialParams D cert hmst).blockOf ox=boundary.original.1 →
      ∀s t : Fin (outerStateGraph D cert hmst).N,(outerStateEquiv D cert hmst).symm s=.ord ox →
        (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
          (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))≤
            (boundary.lower : WithTop ℝ) ↔
          StateDirSCC (outerStateGraph D cert hmst) (fun e => P ((outerStateGraph D cert hmst).len e)) s t) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees),_
  intro out boundary hb
  obtain ⟨P,hzero,hdown,hbound,hP⟩ := outerInnerForest_weak_scc global.terminals boundary hb
  refine ⟨P,hzero,hdown,hbound,?_⟩
  intro ox hxB s t hs
  let u := parts.part (index (.ord ox))
  let v := parts.part (index ((outerStateEquiv D cert hmst).symm t))
  have hgraft := outerGraftedForest_inner_thresholds threshold hthreshold cuts hcuts out boundary ox hxB u v rfl
  apply hgraft.2.trans
  have hp := OuterPrunedInnerForest.bottleneck p index parts global.terminals.trees out.inner u v
  have hsource : out.inner.source=(buildOuterInnerForest p index parts global.terminals.trees).val := by
    rw [out.inner_eq]
    exact buildOuterPrunedInnerForest_source global.terminals
  rw [hp,hsource]
  exact hP ox hxB s t hs

end SSSP.Outer
