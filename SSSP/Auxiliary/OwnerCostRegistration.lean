import SSSP.Auxiliary.OwnerCostReadiness
import SSSP.Auxiliary.OwnerSchedulerInitializationCost
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerClipReadyFor_mono (I : OwnerSchedulerIndex D cert hmst)
    (eligible smaller : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock st ghost)
    (hsub : ∀ a, smaller a → eligible a) :
    OwnerClipReadyFor D cert hmst I smaller clock st ghost := fun a ha => hr a (hsub a ha)

theorem ownerRegisterAtom_clipReadyFor (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (hs : OwnerStorageReady D cert hmst I st) (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hunreg : st.registered (I.familyOrder f pos) = false)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock st ghost) :
    OwnerClipReadyFor D cert hmst I eligible clock
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 ghost := by
  apply ownerClipReadyFor_status D cert hmst I eligible clock st _ ghost hs
    (ownerRegisterAtom_statuses D cert hmst I f right z lo hi pos st)
  · intro a s hs sl ex ps hlive
    by_cases ha : a = I.familyOrder f pos
    · subst a
      rw [hu _ hunreg s hs (I.localRoot _)] at hlive
      cases hlive
    · have hd := congrFun (ownerRegisterAtom_deadline D cert hmst I f right z lo hi pos st) a
      rw [Function.update_of_ne ha] at hd
      exact hd
  · exact hr

theorem ownerRegisterAtom_unregisteredUnclipped (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (hu : OwnerUnregisteredUnclipped D cert hmst I st ghost) :
    OwnerUnregisteredUnclipped D cert hmst I
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 ghost := by
  intro a ha X
  rw [ownerRegisterAtom_registered] at ha
  by_cases heq : a = I.familyOrder f pos
  · subst a
    rw [Function.update_self] at ha
    cases ha
  · rw [Function.update_of_ne heq] at ha
    exact hu a ha X

theorem ownerInitialize_costClipReady (I : OwnerSchedulerIndex D cert hmst) :
    OwnerClipReadyFor D cert hmst I (fun _ => True) (fun _ => 0)
      (ownerInitialize D cert hmst I).val (ownerZeroGhosts D cert hmst I) ∧
      OwnerUnregisteredUnclipped D cert hmst I
        (ownerInitialize D cert hmst I).val (ownerZeroGhosts D cert hmst I) := by
  constructor
  · intro a ha s hs
    constructor
    · intro w cp hw hp
      cases hp
    · intro sl ex ps h
      rw [ownerInitialize_unopened D cert hmst I a s hs (I.localRoot a)] at h
      cases h
  · intro a ha X
    rfl
end SSSP.Auxiliary
