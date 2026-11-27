import SSSP.Auxiliary.OwnerProtectedState
import SSSP.Auxiliary.OwnerPhysicalMonotonic
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerAtomComplete (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (a : Fin I.A) : Prop :=
  ∀ s, st.localState a = some s → ∀ x, (ownerIdealSeeded D cert hmst I a).Protected x →
    s.emitted x = targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj x)

theorem ownerAtomComplete_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (hr : OwnerStorageReady D cert hmst I st)
    (ha : OwnerStateAdvance D cert hmst I st st') (a : Fin I.A)
    (hc : OwnerAtomComplete D cert hmst I st a) : OwnerAtomComplete D cert hmst I st' a := by
  intro s' hs' x hx
  obtain ⟨s,hs⟩ := hr.local_present a
  obtain ⟨after,hafter,he,ht⟩ := ha a s hs
  have heq : after = s' := Option.some.inj (hafter.symm.trans hs')
  subst after
  have h := hc s hs x hx
  rw [ownerRoot_targetDist D cert] at h ⊢
  exact he x (J_aux D cert ((I.bundle a).cap.D.proj x)) h

theorem ownerAtomComplete_retired (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (a : Fin I.A)
    (hl : OwnerProtectedLives D cert hmst I st)
    (hret : ∀ s, st.localState a = some s → s.status (I.localRoot a) = .retired) :
    OwnerAtomComplete D cert hmst I st a := by
  intro s hs x hx
  exact (hl a s hs).retired_complete (I.localRoot a) (hret s hs) x hx (I.localRoot_all a x)

theorem ownerAtomComplete_after_deadline (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (a : Fin I.A) (right : ℝ)
    (hprogress : ∀ s, st.localState a = some s → ProtectedBefore (ownerIdealSeeded D cert hmst I a)
      (I.bundle a).onh s (I.localRoot a) right)
    (hcap : ∀ x, targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ st.deadline a)
    (hcross : st.deadline a < (right : WithTop ℝ)) : OwnerAtomComplete D cert hmst I st a := by
  intro s hs x hx
  exact hprogress s hs x hx (I.localRoot_all a x) ((hcap x).trans_lt hcross)
end SSSP.Auxiliary
