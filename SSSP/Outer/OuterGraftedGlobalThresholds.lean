import SSSP.Outer.OuterInnerActiveFiberBoundary
import SSSP.Outer.OuterGraftedForest
import SSSP.Local.ClassedJoinForestShape
import SSSP.Primitives.TerminalExpansionThresholdCases

/-! On an active global class component, the final graft has exactly the
actual global strict and weak threshold relations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
  buildOuterGlobalTerminals buildOuterPrunedInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_active_global_thresholds :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x : AugState D cert hmst)
      (u v : Fin parts.size),parts.part (index x)=u →
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i) x →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v<
          (p.support.grid.base i : WithTop ℝ) ↔
        (global.forest.index.query (Fin.castAdd G.n (global.terminals.partition.part u))
          (Fin.castAdd G.n (global.terminals.partition.part v))).val<(p.support.grid.base i : WithTop ℝ)) ∧
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v≤
          (p.support.grid.base i : WithTop ℝ) ↔
        (global.forest.index.query (Fin.castAdd G.n (global.terminals.partition.part u))
          (Fin.castAdd G.n (global.terminals.partition.part v))).val≤(p.support.grid.base i : WithTop ℝ)) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x : AugState D cert hmst)
    (u v : Fin parts.size),_ → _ → _
  intro out i x u v hxu active
  have hinj : Function.Injective global.forest.index.leaf := buildClassedJoinForest_leaf_injective source
  have hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t) :=
    buildClassedJoinForest_leaf_is_leaf source
  have hlabels : out.labels u=out.labels v ↔
      out.inner.result.forest.sameComponent (out.inner.result.terminalLeaf u) (out.inner.result.terminalLeaf v) := by
    have hroot := buildOuterPrunedInnerForest_root_iff p index parts global.terminals u v
    dsimp only at hroot
    rw [←out.inner_eq] at hroot
    constructor
    · intro he
      rw [out.labels_eq u,out.labels_eq v] at he
      have hh := hinj he
      apply hroot.mpr
      apply Fin.ext
      exact congrArg (fun t : Fin (global.terminals.partition.size+G.n) => t.val) hh
    · intro he
      rw [out.labels_eq u,out.labels_eq v,hroot.mp he]
  have hzero : global.forest.index.height (out.labels u)=0 := by
    rw [out.labels_eq u]
    exact buildClassedJoinForest_leaf_zero source _
  have hinner : out.inner.result.forest.sameComponent (out.inner.result.terminalLeaf u) (out.inner.result.terminalLeaf v) →
      forestBottleneckValue out.inner.result.forest out.inner.result.height out.inner.result.terminalLeaf u v<
        (p.support.grid.base i : WithTop ℝ) := by
    intro hc
    have hroot := buildOuterPrunedInnerForest_root_iff p index parts global.terminals u v
    dsimp only at hroot
    rw [←out.inner_eq] at hroot
    have hh := outerInner_active_fiber_bottleneck global.terminals i x u v hxu active (hroot.mp hc)
    dsimp only at hh
    rw [←out.inner_eq] at hh
    exact hh
  have hresult := out.expansion.thresholds_global
    (OuterGraftedForest.owner_roots_injective global out hinj)
    (OuterGraftedForest.owner_is_leaf global out hleaf) u v (p.support.grid.base i)
    (p.support.grid.base_pos i) hlabels hzero hinner
  have hvalue : forestBottleneckValue global.forest.index.forest global.forest.index.height out.labels u v=
      (global.forest.index.query (Fin.castAdd G.n (global.terminals.partition.part u))
        (Fin.castAdd G.n (global.terminals.partition.part v))).val := by
    rw [KruskalMergeIndex.query_val]
    unfold forestBottleneckValue
    rw [out.labels_eq u,out.labels_eq v]
    rfl
  rw [hvalue] at hresult
  exact hresult

end SSSP.Outer
