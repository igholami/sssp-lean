import SSSP.Routing.SampleAndPrune
import SSSP.Model.CertifiedComposition

/-! Accepted-round simplicity is an erased invariant, not a runtime graph
predicate. Numeric assignments and remaining-edge lists are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def runCertificateLoop (G : PivotGraph) :
    ℕ → (U : List (Fin G.M)) → SimpleEdgeList G U → LVComp ((Fin G.M→ℕ)×List ℝ)
  | 0,U,_ =>LVComp.ofComp (runBaseCertificateAssignments G U)
  | fuel+1,U,simple =>
    if large : 32*G.t<U.length then
      LVComp.seqWith (runAcceptedCertificateRound G U simple large) fun outcome supported =>
        let round := outcome.val
        have remainingSimple : SimpleEdgeList G round.2.1 :=
          runAcceptedCertificateRound_simple G U simple large outcome supported
        LVComp.seq (runCertificateLoop G fuel round.2.1 remainingSimple) fun recursive =>
          LVComp.ofComp (
            Comp.bind (mergeCertificateAssignments round.2.2.length round.1 recursive.1 round.2.1) fun merged =>
            Comp.bind (Comp.emitN .arrayWrite recursive.2.length (round.2.2++recursive.2)) fun records =>
              Comp.pure (merged,records))
    else LVComp.ofComp (runBaseCertificateAssignments G U)

 theorem runCertificateLoop_eq_reference (G : PivotGraph) :
    ∀fuel U simple,runCertificateLoop G fuel U simple=certLoopAux G fuel U simple := by
  intro fuel
  induction fuel with
  | zero => intro U simple; rfl
  | succ fuel ih =>
    intro U simple
    rw [runCertificateLoop,certLoopAux]
    by_cases large : 32*G.t<U.length
    · rw [dif_pos large,dif_pos large]
      apply LVComp.seqWith_eq_seq
      intro outcome supported
      have remainingSimple := runAcceptedCertificateRound_simple G U simple large outcome supported
      rw [dif_pos remainingSimple]
      dsimp only
      rw [ih]
      rfl
    · rw [dif_neg large,dif_neg large]
      rfl
end SSSP.Routing
