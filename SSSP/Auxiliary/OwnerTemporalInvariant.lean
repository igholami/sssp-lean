import SSSP.Auxiliary.OwnerGlobalGraph
import SSSP.Auxiliary.OwnerRegistrationReadyFor
import SSSP.Auxiliary.OwnerVisitReady
import SSSP.Auxiliary.OwnerReadyClock
import SSSP.Auxiliary.OwnerVisitSemantics
import SSSP.Auxiliary.OwnerAtomCompletion
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

structure OwnerTemporalInvariant (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) : Prop where
  numeric : OwnerRegistrationInv D cert hmst I clock st
  provenance : OwnerClockProvenance D cert hmst I m clock
  graph : OwnerGlobalGraph D cert hmst I m st
  frontiers : OwnerProtectedFrontiers D cert hmst I clock st
  ready : OwnerReadyFor D cert hmst I eligible clock st
  cap : ∀ a, st.registered a = true → ∀ x,
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ st.deadline a
  covered : ∀ a, eligible a ∨ OwnerAtomComplete D cert hmst I st a

theorem ownerRegisterAtom_temporal (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (m : Fin I.M)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hclock : ∀ a, I.familyOf a = f → clock a ≤ right)
    (hunreg : st.registered (I.familyOrder f pos) = false)
    (hkey : st.familyKeys f pos = (z : WithTop ℝ)) (htime : clock (I.familyOrder f pos) ≤ z) :
    OwnerTemporalInvariant D cert hmst I m eligible clock
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  obtain ⟨u,hu,hz⟩ := h.numeric.keys f pos z hkey
  let a := I.familyOrder f pos
  let x := (I.bundle a).cap.nativeEntry (atomVertIdx D cert (I.rep a) u hu)
  have hx : (I.bundle a).cap.D.proj x = u := by
    dsimp only [x]
    rw [ownerIdeal_native_proj,atomVertProj_atomVertIdx]
  have hxz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (z : WithTop ℝ) := by
    rw [hx,ownerRoot_targetDist D cert]
    exact WithTop.coe_le_coe.mpr hz
  have hadv := ownerStateDecrease_advance D cert hmst I
    (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st)
  refine ⟨ownerRegisterAtom_registrationInv D cert hmst I clock f right z lo hi pos st h.numeric hclock x hxz,
    h.provenance,ownerRegisterAtom_globalGraph D cert hmst I f right z lo hi pos st m h.numeric.storage h.graph,
    ownerProtectedFrontiers_preserved D cert hmst I clock h.numeric.storage hadv h.frontiers,
    ownerRegisterAtom_readyFor D cert hmst I eligible clock f right z lo hi pos st h.numeric h.ready hclock hunreg hkey htime x hxz,?_,?_⟩
  · intro b hb y
    by_cases heq : b = a
    · subst b
      exact ownerRegisterAtom_cap_sound D cert hmst I f right z lo hi pos st h.numeric.keys hkey y
    · have hreg := congrFun (ownerRegisterAtom_registered D cert hmst I f right z lo hi pos st) b
      rw [Function.update_of_ne heq] at hreg
      have hdeadline := congrFun (ownerRegisterAtom_deadline D cert hmst I f right z lo hi pos st) b
      rw [Function.update_of_ne heq] at hdeadline
      rw [hdeadline]
      exact h.cap b (hreg.symm.trans hb) y
  · intro b
    rcases h.covered b with hb | hb
    · exact Or.inl hb
    · exact Or.inr (ownerAtomComplete_advance D cert hmst I h.numeric.storage hadv b hb)
end SSSP.Auxiliary
