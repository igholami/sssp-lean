import SSSP.Outer.StoredOuterGraphPreparation
import SSSP.Outer.OuterStateGraph

/-! Scalar threshold SCCs of the actual returned augmented graph correspond to
the paper numbering. The endpoint equivalence is used only in proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
 theorem outerStateGraph_scalar_scc_iff {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (P : ℝ→Prop) (hzero : P 0) (down : ∀{a c : ℝ},a≤c → P c → P a)
    (x y : AugState D cert hmst) :
    StateDirSCC (outerStateGraph D cert hmst) (fun e =>P ((outerStateGraph D cert hmst).len e))
      (outerStateEquiv D cert hmst x) (outerStateEquiv D cert hmst y) ↔
      OuterDirThresholdSCC D cert hmst P x y := by
  have h := (outerStateGraph_scc_iff_join D cert hmst (leW:=P) hzero down
    (outerStateEquiv D cert hmst x) (outerStateEquiv D cert hmst y)).trans
      (outer_threshold_join_iff_scc D cert hmst hzero down _ _)
  simpa only [Equiv.symm_apply_apply] using h

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables)

noncomputable def numericOuterStateEquiv : Fin prep.radial.state.graph.N≃Fin (outerStateGraph D cert hmst).N :=
  prep.special.index.symm.trans (outerStateEquiv D cert hmst)

 theorem numericOuterState_scc_iff (P : ℝ→Prop) (hzero : P 0)
    (down : ∀{a c : ℝ},a≤c → P c → P a) (s t : Fin prep.special.size) :
    StateDirSCC prep.radial.state.graph (fun e =>P (prep.radial.state.graph.len e)) s t ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun e =>P ((outerStateGraph D cert hmst).len e))
        (numericOuterStateEquiv prep s) (numericOuterStateEquiv prep t) := by
  have actual := prep.radial.state.threshold_scc_iff P hzero down (prep.special.index.symm s) (prep.special.index.symm t)
  simp only [Equiv.apply_symm_apply] at actual
  have paper := outerStateGraph_scalar_scc_iff D cert hmst P hzero down
    (prep.special.index.symm s) (prep.special.index.symm t)
  exact actual.trans paper.symm
end SSSP.Outer
