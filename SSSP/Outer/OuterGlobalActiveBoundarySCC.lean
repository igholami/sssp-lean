import SSSP.Outer.OuterGlobalBoundaryFibers
import SSSP.Outer.OuterGlobalJoinLifting

/-! Exact raw graph SCC boundaries of the actual global class forest on its
active component. Lower fibers use the strengthened global boundary lemma. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

private theorem gridBase_cast {A B : DoublingGrid} (h : A=B) (i : Fin B.len) :
    A.base (Fin.cast (congrArg DoublingGrid.len h).symm i)=B.base i := by cases h;rfl

theorem outerGlobal_same_fiber_lower_join (i : Fin p.support.grid.len)
    (x y : AugState D cert hmst)
    (same : terminals.stateTerminal (index x)=terminals.stateTerminal (index y))
    (active : IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i) x) :
    OuterJoinConnected D cert hmst (fun w => w<p.support.grid.base i) x y := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  have hgrid : ctx.globGrid=p.support.grid := p.grid_eq
  let j : Fin ctx.globGrid.len := Fin.cast (congrArg DoublingGrid.len hgrid).symm i
  have hbase : ctx.globGrid.base j=p.support.grid.base i := gridBase_cast hgrid i
  have hcoarse := outerGlobalTerminals_same_coarse terminals same
  have hlift := outerGlobalCoarse_active_lower_join ctx j hcoarse (by
    simpa only [Equiv.symm_apply_apply,hbase] using active)
  simpa only [Equiv.symm_apply_apply,hbase] using hlift

variable (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGlobalClassForest_active_strict_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N)
    (active : IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i)
      ((outerStateEquiv D cert hmst).symm s)) :
    ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm s)))
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm t)))).val<
        (p.support.grid.base i : WithTop ℝ) ↔
    StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<p.support.grid.base i) s t := by
  have hquery := outerGlobalClassForest_connected_strict terminals threshold hthreshold cuts hcuts hcomplete i
    ((outerStateEquiv D cert hmst).symm s) ((outerStateEquiv D cert hmst).symm t)
  apply hquery.trans
  have hscc := outerStateGraph_scc_iff_join D cert hmst (leW:=fun w => w<p.support.grid.base i)
    (p.support.grid.base_pos i) (by intro a c hac hc;exact hac.trans_lt hc) s t
  apply Iff.trans ?_ hscc.symm
  constructor
  · rintro (same|path)
    · exact outerGlobal_same_fiber_lower_join terminals i _ _ same active
    · exact path
  · exact Or.inr

theorem outerGlobalClassForest_active_weak_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (i : Fin p.support.grid.len) (s t : Fin (outerStateGraph D cert hmst).N)
    (active : IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) (2*p.support.grid.base i)
      ((outerStateEquiv D cert hmst).symm s)) :
    ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm s)))
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm t)))).val≤
        (p.support.grid.base i : WithTop ℝ) ↔
    StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<2*p.support.grid.base i) s t := by
  have hquery := outerGlobalClassForest_connected_boundary terminals threshold hthreshold cuts hcuts hcomplete i
    ((outerStateEquiv D cert hmst).symm s) ((outerStateEquiv D cert hmst).symm t)
  apply hquery.trans
  have hscc := outerStateGraph_scc_iff_join D cert hmst (leW:=fun w => w<2*p.support.grid.base i)
    (by linarith [p.support.grid.base_pos i]) (by intro a c hac hc;exact hac.trans_lt hc) s t
  apply Iff.trans ?_ hscc.symm
  constructor
  · rintro (same|path)
    · have hcoarse := outerGlobalTerminals_same_coarse terminals same
      have hpath := (outerGlobalCoarse_active_join (mkOuterGridCtxOf D cert hmst p.inputs)
        (2*p.support.grid.base i) (by linarith [p.support.grid.base_pos i]) hcoarse
        (by simpa only [Equiv.symm_apply_apply] using active)).2
      simpa only [Equiv.symm_apply_apply] using hpath
    · exact path
  · exact Or.inr

end SSSP.Outer
