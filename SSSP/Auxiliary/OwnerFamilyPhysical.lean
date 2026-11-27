import SSSP.Auxiliary.OwnerTemporalInvariant
import SSSP.Auxiliary.OwnerIdealCoverage
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerTemporal_family_before (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (f : Fin I.F) (right : ℝ)
    (hclock : ∀ a, eligible a → I.familyOf a = f → clock a = right) :
    ∀ a, I.familyOf a = f → ∀ s, st.localState a = some s →
      ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) right := by
  intro a ha s hs
  rcases h.covered a with he | he
  · rw [← hclock a he ha]
    exact h.frontiers a s hs
  · intro x hx hanc hd
    exact he s hs x hx

theorem ownerFamily_before_physical (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st)
    (f : Fin I.F) (right : ℝ)
    (hbefore : ∀ a, I.familyOf a = f → ∀ s, st.localState a = some s →
      ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) right)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert)
    (hf : I.familyOf (I.atomOfVertex v hv) = f) (hd : J_aux D cert v < right) :
    OwnerPhysicalEmitted D cert hmst I st v := by
  obtain ⟨x,hx,hprotected⟩ := ownerIdeal_physical_coverage D cert hmst I v hv
  obtain ⟨s,hs⟩ := hr.local_present (I.atomOfVertex v hv)
  have he := hbefore (I.atomOfVertex v hv) hf s hs x hprotected (I.localRoot_all _ x)
  change targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
    ((I.bundle (I.atomOfVertex v hv)).cap.D.proj x) < (right : WithTop ℝ) →
    s.emitted x = targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
    ((I.bundle (I.atomOfVertex v hv)).cap.D.proj x) at he
  have hdist : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.atomOfVertex v hv)).cap.D.proj x) = (J_aux D cert v : WithTop ℝ) := by
    rw [hx,ownerRoot_targetDist D cert]
  have hem := he (by rw [hdist]; exact WithTop.coe_lt_coe.mpr hd)
  exact ⟨I.atomOfVertex v hv,s,x,hs,hx,hem.trans hdist⟩
end SSSP.Auxiliary
