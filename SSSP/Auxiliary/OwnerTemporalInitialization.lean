import SSSP.Auxiliary.OwnerTemporalInvariant
import SSSP.Auxiliary.OwnerProtectedInitialization
import SSSP.Auxiliary.OwnerRegistrationEffects
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Concrete initialization establishes the complete temporal master invariant
at the first marker, with every local context eligible and its clock zero. -/
theorem ownerInitialize_temporal (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (hfirst : I.markerOrder.idxOf m = 0) :
    OwnerTemporalInvariant D cert hmst I m (fun _ => True) (fun _ => 0)
      (ownerInitialize D cert hmst I).val := by
  refine ⟨ownerInitialize_registrationInv D cert hmst I,
    ownerClockProvenance_zero D cert hmst I m,?_,?_,?_,?_,fun _ => Or.inl trivial⟩
  · refine ⟨ownerInitialize_baseOffersPosted D cert hmst I,
      ownerInitialize_externalRelaxed D cert hmst I,?_,?_⟩
    · intro v hv hbefore
      rw [hfirst] at hbefore
      omega
    · intro a s hs
      exact ownerInitialize_protectedLifecycle D cert hmst I a s hs
  · intro a s hs
    exact ownerProtectedBefore_zero D cert hmst I a s
  · intro a ha s hs
    exact ownerInitialize_cellReady D cert hmst I a s hs
  · intro a hregistered x
    rw [ownerInitialize_registered] at hregistered
    cases hregistered
end SSSP.Auxiliary
