import SSSP.Auxiliary.OwnerIdealAvailability
import SSSP.Auxiliary.OwnerStateAdvance
import SSSP.Auxiliary.OwnerRegistrationEffects
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerPhysicalEmitted_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I}
    (ha : OwnerStateAdvance D cert hmst I st st') (v : Fin (auxGraph D cert).n)
    (hv : OwnerPhysicalEmitted D cert hmst I st v) : OwnerPhysicalEmitted D cert hmst I st' v := by
  obtain ⟨a,s,x,hs,hx,he⟩ := hv
  obtain ⟨after,hafter,hem,ht⟩ := ha a s hs
  exact ⟨a,after,x,hafter,hx,hem x _ he⟩

theorem ownerExactBeforeMarker_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I}
    (ha : OwnerStateAdvance D cert hmst I st st') (m : Fin I.M)
    (hb : OwnerExactBeforeMarker D cert hmst I st m) : OwnerExactBeforeMarker D cert hmst I st' m := by
  intro v hv ht
  exact ownerPhysicalEmitted_advance D cert hmst I ha v (hb v hv ht)

theorem ownerPostPending_exactBefore (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (m : Fin I.M) (hb : OwnerExactBeforeMarker D cert hmst I st m) :
    OwnerExactBeforeMarker D cert hmst I (ownerPostPending D cert hmst I v value st).val m :=
  ownerExactBeforeMarker_advance D cert hmst I
    (ownerStateDecrease_advance D cert hmst I (ownerPostPending_stateDecrease D cert hmst I v value st)) m hb

theorem ownerRegisterAtom_exactBefore (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (hb : OwnerExactBeforeMarker D cert hmst I st m) :
    OwnerExactBeforeMarker D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 m :=
  ownerExactBeforeMarker_advance D cert hmst I
    (ownerStateDecrease_advance D cert hmst I (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st)) m hb
end SSSP.Auxiliary
