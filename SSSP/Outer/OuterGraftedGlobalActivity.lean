import SSSP.Outer.OuterGraftedBottleneckCases
import SSSP.Outer.OuterGlobalJoinLifting
import SSSP.Local.ClassedJoinForestShape

/-! A genuine global pair at a weak boundary makes its whole final component
active at the corresponding doubled original threshold. -/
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

theorem outerGraftedForest_cross_active :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x y : AugState D cert hmst),
      global.terminals.stateTerminal (index x)≠global.terminals.stateTerminal (index y) →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
        (parts.part (index x)) (parts.part (index y))≤(p.support.grid.base i : WithTop ℝ) →
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i) x ∧
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i) y := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x y : AugState D cert hmst),_ → _ → _
  intro out i x y different hquery
  have hvalue := out.cross_bottleneck_value (buildClassedJoinForest_leaf_injective source)
    (buildClassedJoinForest_leaf_is_leaf source) (parts.part (index x)) (parts.part (index y)) different
  rw [hvalue] at hquery
  have hrecords := (global.forest.threshold i _ _).mp hquery
  have hlift := outerGlobalRecords_active_lift global.terminals threshold hthreshold cuts hcuts
    (2*p.support.grid.base i) (by linarith [p.support.grid.base_pos i]) x y different hrecords
  exact ⟨hlift.1,hlift.2.1⟩

theorem outerGraftedForest_global_component_active :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x y z : AugState D cert hmst),
      global.terminals.stateTerminal (index x)≠global.terminals.stateTerminal (index y) →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
        (parts.part (index x)) (parts.part (index y))≤(p.support.grid.base i : WithTop ℝ) →
      forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
        (parts.part (index x)) (parts.part (index z))≤(p.support.grid.base i : WithTop ℝ) →
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i) z := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (i : Fin p.support.grid.len) (x y z : AugState D cert hmst),_ → _ → _ → _
  intro out i x y z different hxy hxz
  by_cases hxzID : global.terminals.stateTerminal (index x)=global.terminals.stateTerminal (index z)
  · have hactive := (outerGraftedForest_cross_active threshold hthreshold cuts hcuts out i x y different hxy).1
    have hproject : outerGlobalJoinIndex global.terminals (.inl x)=outerGlobalJoinIndex global.terminals (.inl z) :=
      congrArg (Fin.castAdd G.n) hxzID
    exact (outerGlobalJoinIndex_active_fiber global.terminals (2*p.support.grid.base i)
      (by linarith [p.support.grid.base_pos i]) (.inl x) (.inl z) hactive hproject).1
  · exact (outerGraftedForest_cross_active threshold hthreshold cuts hcuts out i x z hxzID hxz).2

end SSSP.Outer
