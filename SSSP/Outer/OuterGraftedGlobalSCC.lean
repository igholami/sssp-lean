import SSSP.Outer.OuterGraftedForest
import SSSP.Outer.OuterGlobalRootSemantics

/-! The actual final expanded forest has precisely the original graph's
unrestricted SCCs, after all suppression and terminal pruning. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

theorem outerGraftedForest_global_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀(out : OuterGraftedForest global) (s t : Fin (outerStateGraph D cert hmst).N),
      out.expansion.result.forest.sameComponent
        (out.expansion.result.terminalLeaf (parts.part (index ((outerStateEquiv D cert hmst).symm s))))
        (out.expansion.result.terminalLeaf (parts.part (index ((outerStateEquiv D cert hmst).symm t)))) ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun _ => True) s t := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀(out : OuterGraftedForest global) (s t : Fin (outerStateGraph D cert hmst).N),_
  intro out s t
  rw [OuterGraftedForest.sameComponent global out]
  exact outerGlobalClassForest_global_scc global.terminals threshold hthreshold cuts hcuts hcomplete s t

end SSSP.Outer
