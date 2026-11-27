import SSSP.Auxiliary.OwnerSchedulerPotential
import SSSP.Evaluation.SlotPotential
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical

/-- The fresh local resource is charged to the actual initialization trace
and the hierarchy's proved size and normalization parameters. -/
theorem ownerLocal_initialization_amortized {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N)
    (offer : Fin D.N → WithTop ℝ) :
    let call := initEvalState ONH hN offer
    let ghost : GhostState ONH :=
      {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}
    (call.cost : ℝ) + 2 * evalPot ONH call.val ghost (fun _ => False) ≤
      10020 * (D.N : ℝ) * tau D.N +
      2 * evalC0 * (D.M : ℝ) + 840 * evalC0 * ONH.c0 * (D.N : ℝ) := by
  dsimp only
  obtain ⟨cuts, hs, ht, he, hstatus, hcost⟩ := initEvalState_spec ONH hN offer
  have hp := initPot_le ONH (initEvalState ONH hN offer).val hstatus
  have hc : (0 : ℝ) ≤ ((initEvalState ONH hN offer).cost : ℝ) := Nat.cast_nonneg _
  push_cast at hcost
  dsimp only at hp
  nlinarith

end SSSP.Auxiliary
