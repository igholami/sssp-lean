import SSSP.Outer.OuterGlobalInnerSeparation
import SSSP.Outer.OuterGraftedForest
import SSSP.Primitives.TerminalExpansionThresholdCases

/-! Actual inner boundaries pass through the implemented final graft exactly.
Cross-component attachments are proved above each such boundary. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
  buildOuterPrunedInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_inner_thresholds :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees)
      (ox : StateVertex (outerRadialParams D cert hmst)),
      (outerRadialParams D cert hmst).blockOf ox=boundary.original.1 →
      ∀u v : Fin parts.size,global.terminals.partition.part u=global.terminals.stateTerminal (index (.ord ox)) →
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v<
          (boundary.lower : WithTop ℝ) ↔
        forestBottleneckValue out.inner.result.forest out.inner.result.height out.inner.result.terminalLeaf u v<
          (boundary.lower : WithTop ℝ)) ∧
      (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v≤
          (boundary.lower : WithTop ℝ) ↔
        forestBottleneckValue out.inner.result.forest out.inner.result.height out.inner.result.terminalLeaf u v≤
          (boundary.lower : WithTop ℝ)) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees)
    (ox : StateVertex (outerRadialParams D cert hmst)),_ → ∀u v : Fin parts.size,_ → _
  intro out boundary ox hxB u v hu
  have hinj : Function.Injective global.forest.index.leaf := buildClassedJoinForest_leaf_injective source
  have hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t) :=
    buildClassedJoinForest_leaf_is_leaf source
  apply out.expansion.thresholds_inner
    (OuterGraftedForest.owner_roots_injective global out hinj)
    (OuterGraftedForest.owner_is_leaf global out hleaf) u v boundary.lower
  · have hroot := buildOuterPrunedInnerForest_root_iff p index parts global.terminals u v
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
      have hh := hroot.mp he
      rw [out.labels_eq u,out.labels_eq v,hh]
  · intro hdifferent
    have hcast : Fin.castAdd G.n (global.terminals.partition.part u)≠
        Fin.castAdd G.n (global.terminals.partition.part v) := by
      intro he
      apply hdifferent
      rw [out.labels_eq u,out.labels_eq v,he]
    have hdiff : outerGlobalJoinIndex global.terminals (.inl (.ord ox))≠
        Fin.castAdd G.n (global.terminals.partition.part v) := by
      change Fin.castAdd G.n (global.terminals.stateTerminal (index (.ord ox)))≠_
      rw [←hu]
      exact hcast
    have hsep := outerGlobalClassForest_inner_event_separated global.terminals threshold hthreshold cuts hcuts
      boundary ox hxB (Fin.castAdd G.n (global.terminals.partition.part v)) hdiff
    change (boundary.lower : WithTop ℝ)<(global.forest.index.query
      (Fin.castAdd G.n (global.terminals.stateTerminal (index (.ord ox))))
      (Fin.castAdd G.n (global.terminals.partition.part v))).val at hsep
    rw [←hu] at hsep
    have hvalue : forestBottleneckValue global.forest.index.forest global.forest.index.height out.labels u v=
        (global.forest.index.query (Fin.castAdd G.n (global.terminals.partition.part u))
          (Fin.castAdd G.n (global.terminals.partition.part v))).val := by
      rw [KruskalMergeIndex.query_val]
      unfold forestBottleneckValue
      rw [out.labels_eq u,out.labels_eq v]
      rfl
    rw [hvalue]
    exact hsep

theorem outerGraftedForest_inner_boundary_component :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees)
      (ox : StateVertex (outerRadialParams D cert hmst)),
      (outerRadialParams D cert hmst).blockOf ox=boundary.original.1 →
      ∀u v : Fin parts.size,global.terminals.partition.part u=global.terminals.stateTerminal (index (.ord ox)) →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v≤
        (boundary.lower : WithTop ℝ) → global.terminals.partition.part u=global.terminals.partition.part v := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (boundary : OuterInnerEvent p index parts global.terminals.trees)
    (ox : StateVertex (outerRadialParams D cert hmst)),_ → ∀u v : Fin parts.size,_ → _ → _
  intro out boundary ox hxB u v hu hquery
  have hinner := (outerGraftedForest_inner_thresholds threshold hthreshold cuts hcuts out boundary ox hxB u v hu).2.mp hquery
  have hroot := buildOuterPrunedInnerForest_root_iff p index parts global.terminals u v
  dsimp only at hroot
  rw [←out.inner_eq] at hroot
  apply hroot.mp
  by_contra hc
  have hn : out.inner.result.forest.lca (out.inner.result.terminalLeaf u) (out.inner.result.terminalLeaf v)=none :=
    (out.inner.result.forest.lca_eq_none_iff _ _).mpr hc
  have hbad : (⊤ : WithTop ℝ)≤(boundary.lower : WithTop ℝ) := by
    simpa only [forestBottleneckValue,hn] using hinner
  exact (not_le_of_gt (WithTop.coe_lt_top boundary.lower)) hbad

end SSSP.Outer
