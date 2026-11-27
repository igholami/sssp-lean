import SSSP.Auxiliary.OwnerFamilyTemporalFull
import SSSP.Auxiliary.OwnerJointVisitCost
import SSSP.Auxiliary.OwnerCostRegistration
import SSSP.Auxiliary.OwnerSchedulerHistory
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerTotalResource (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I) : ℝ :=
  ownerSchedulerPotential D cert hmst I st ghost + 16043 * ownerExitResource D cert hmst I st

def OwnerFamilyCostPost (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (initialEligible : Fin I.A → Prop) (initialClock : Fin I.A → ℝ)
    (initialState : OwnerSchedulerState D cert hmst I)
    (out : List (EvalPiece (I.familySize cell.family)) × OwnerSchedulerState D cert hmst I)
    (cost budget : ℝ) : Prop :=
  ∃ eligible clock cuts ghost, OwnerTemporalInvariant D cert hmst I m eligible clock out.2 ∧
    OwnerCursorPhases D cert hmst I cell.family cell.left cell.right out.1.reverse [] eligible clock ∧
    (∀ a, I.familyOf a ≠ cell.family → clock a = initialClock a ∧ (eligible a ↔ initialEligible a)) ∧
    OwnerStateAdvance D cert hmst I initialState out.2 ∧
    OwnerLocalCostInv D cert hmst I out.2 cuts ghost ∧
    OwnerClipReadyFor D cert hmst I eligible clock out.2 ghost ∧
    OwnerUnregisteredUnclipped D cert hmst I out.2 ghost ∧
    cost + ownerTotalResource D cert hmst I out.2 ghost ≤ budget

theorem OwnerFamilyCostPost.cost_mono (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (initialEligible : Fin I.A → Prop) (initialClock : Fin I.A → ℝ)
    (initialState : OwnerSchedulerState D cert hmst I)
    (out : List (EvalPiece (I.familySize cell.family)) × OwnerSchedulerState D cert hmst I)
    (c₁ b₁ c₂ b₂ : ℝ)
    (hp : OwnerFamilyCostPost D cert hmst I m cell initialEligible initialClock initialState out c₁ b₁)
    (hbudget : c₂ - c₁ + b₁ ≤ b₂) :
    OwnerFamilyCostPost D cert hmst I m cell initialEligible initialClock initialState out c₂ b₂ := by
  obtain ⟨eligible,clock,cuts,ghost,ht,hphase,houtside,hadvance,hl,hr,hu,hcost⟩ := hp
  exact ⟨eligible,clock,cuts,ghost,ht,hphase,houtside,hadvance,hl,hr,hu,by linarith⟩
end SSSP.Auxiliary
