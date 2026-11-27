import SSSP.Auxiliary.OwnerCoordinateComputation
import SSSP.Auxiliary.OwnerSchedulerRuntimeRefinement
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
noncomputable def computeOwnerCoordinatesRuntime
    (prepare : Comp (CertifiedOwnerSchedulerInput D cert hmst))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀ v, projection v = auxProj D v) :
    Comp {coordinate : Fin G.n → ℝ // ∀ v, coordinate v = J D cert v} :=
  Comp.bind prepare fun input =>
    let labels := ownerDistancesWithIndexRuntime D cert hmst input.index
    have hlabels : labels.val = fun v => (J_aux D cert v : WithTop ℝ) :=
      (ownerDistancesWithIndexRuntime_refines D cert hmst input.index).val_eq.trans
        (ownerDistancesWithIndex_correct D cert hmst input.index input.activations)
    Comp.bind (⟨⟨labels.val, hlabels⟩, labels.trace⟩ :
      Comp {values : Fin (auxGraph D cert).n → WithTop ℝ //
        values = fun v => (J_aux D cert v : WithTop ℝ)}) fun actual =>
      let copies := copyOwnerCoordinateLabels D cert projection actual.val (List.finRange G.n)
      { val := ⟨copies.val, by
          intro v
          rw [copyOwnerCoordinateLabels_val D cert projection actual.val _ v (List.mem_finRange v),
            actual.property, projection_eq v]
          rfl⟩
        trace := copies.trace }


theorem computeOwnerCoordinatesRuntime_cost
 (prepare : Comp (CertifiedOwnerSchedulerInput D cert hmst))
 (projection : Fin G.n→Fin (auxGraph D cert).n)
 (projection_eq : ∀v,projection v=auxProj D v) :
 ((computeOwnerCoordinatesRuntime D cert hmst prepare projection projection_eq).cost : ℝ)≤
 (prepare.cost : ℝ)+1600000000*(treeQueryOverhead : ℝ)*
  ((G.m : ℝ)+(G.n : ℝ)*tau G.n)+5*(G.n : ℝ)+1 := by
 have hs := ownerDistancesWithIndex_cost_le D cert hmst prepare.val.index
  prepare.val.activations prepare.val.c0_le
 have hr := (ownerDistancesWithIndexRuntime_refines D cert hmst prepare.val.index).cost_le
 have hrR : ((ownerDistancesWithIndexRuntime D cert hmst prepare.val.index).cost : ℝ)≤
  8*((ownerDistancesWithIndex D cert hmst prepare.val.index).cost : ℝ) := by exact_mod_cast hr
 unfold computeOwnerCoordinatesRuntime
 simp only [Comp.bind_cost']
 change ((prepare.cost+((ownerDistancesWithIndexRuntime D cert hmst prepare.val.index).cost+
  (copyOwnerCoordinateLabels D cert projection
   (ownerDistancesWithIndexRuntime D cert hmst prepare.val.index).val (List.finRange G.n)).cost) : ℕ) : ℝ)≤_
 rw [copyOwnerCoordinateLabels_cost,List.length_finRange]
 push_cast
 linarith only [hs,hrR]
end SSSP.Auxiliary
