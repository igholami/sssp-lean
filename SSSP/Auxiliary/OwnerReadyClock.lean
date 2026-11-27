import SSSP.Auxiliary.OwnerReadyPosting
import SSSP.Auxiliary.OwnerRegistrationSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Advancing unopened contexts uses their actual empty clipping history; every
already opened context keeps its original temporal witness. -/
theorem ownerReadyFor_change_unopened_clock (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock nextClock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerReadyFor D cert hmst I eligible clock st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hc : OwnerCleanFrontiers D cert hmst I nextClock st)
    (hchange : ∀ a, nextClock a ≠ clock a → st.registered a = false) :
    OwnerReadyFor D cert hmst I eligible nextClock st := by
  intro a ha s hslot
  by_cases heq : nextClock a = clock a
  · rw [heq]
    exact hr a ha s hslot
  · obtain ⟨cuts,ghost,hstruct,hghost⟩ := hs a s hslot
    exact ownerCellReady_unopened D cert hmst I a (nextClock a) (st.deadline a) s cuts hstruct
      (hf a s hslot) (hu a (hchange a heq) s hslot) (hc a s hslot)
end SSSP.Auxiliary
