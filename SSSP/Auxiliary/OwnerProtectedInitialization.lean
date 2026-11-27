import SSSP.Auxiliary.OwnerRegistrationSemantics
import SSSP.Auxiliary.OwnerCellProtected
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerInitialize_protectedLifecycle (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a)
    (hs : (ownerInitialize D cert hmst I).val.localState a = some s) :
    ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s := by
  constructor
  · intro y hy hne
    exact False.elim (hne (ownerInitialize_emitted_top D cert hmst I a s hs y))
  · intro X hret y hy hanc
    rw [ownerInitialize_unopened D cert hmst I a s hs X] at hret
    cases hret

theorem ownerProtectedBefore_zero (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a) :
    ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) 0 := by
  intro y hy hanc hd
  change targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
    ((I.bundle a).cap.D.proj y) < (0 : WithTop ℝ) at hd
  rw [ownerRoot_targetDist D cert] at hd
  have hnonneg : (0 : WithTop ℝ) ≤
      (J_aux D cert ((I.bundle a).cap.D.proj y) : WithTop ℝ) :=
    WithTop.coe_le_coe.mpr (J_aux_nonneg D cert _)
  exact False.elim (not_lt_of_ge hnonneg hd)

/-- The actual initialized scheduler satisfies the complete registration-side
local, key, feasibility, and zero-frontier invariant. -/
theorem ownerInitialize_registrationInv (I : OwnerSchedulerIndex D cert hmst) :
    OwnerRegistrationInv D cert hmst I (fun _ => 0) (ownerInitialize D cert hmst I).val := by
  refine ⟨ownerInitialize_storageReady D cert hmst I,
    ownerInitialize_localStructural D cert hmst I,
    ownerInitialize_unregisteredUnopened D cert hmst I,
    ownerInitialize_pendingLower D cert hmst I,
    ownerInitialize_familyKeysFeasible D cert hmst I,
    ownerInitialize_familyKeyClean D cert hmst I,?_,
    ownerInitialize_labelsFeasible D cert hmst I,
    ownerInitialize_localFeasible D cert hmst I⟩
  intro a s hs
  obtain ⟨cuts,ghost,hstruct,hghost,hfeas,hclean,hrest⟩ := ownerInitialize_cellReady D cert hmst I a s hs
  exact hclean
end SSSP.Auxiliary
