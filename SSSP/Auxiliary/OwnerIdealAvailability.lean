import SSSP.Auxiliary.OwnerExternalRelaxation
import SSSP.Auxiliary.OwnerIdealWitness
import SSSP.Auxiliary.OwnerFamilyGeometry
import SSSP.Auxiliary.OwnerMarkerOrder
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerPhysicalEmitted (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (v : Fin (auxGraph D cert).n) : Prop :=
  ∃ a s x, st.localState a = some s ∧ (I.bundle a).cap.D.proj x = v ∧
    s.emitted x = (J_aux D cert v : WithTop ℝ)

def OwnerExactBeforeMarker (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M) : Prop :=
  ∀ v (hv : v ≠ auxRoot D cert),
    (ownerMarkerOrder D cert hmst I).idxOf
      (cellStartMarker D cert hv (J_aux_sandwich D cert hmst v).2.1) < I.markerOrder.idxOf m →
    OwnerPhysicalEmitted D cert hmst I st v

private theorem head_eq_of_step {u v : Fin (auxGraph D cert).n}
    {e : Fin (auxGraph D cert).m} (hs : (auxGraph D cert).toMultigraph.EdgeStep u v e) :
    ownerExitHead D cert u e = v := by
  classical
  unfold ownerExitHead
  rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp [h1,h2]
  · by_cases huv : u = v
    · simp [h1,h2,huv]
    · simp [h1,Ne.symm huv]

/-- A tight ideal entry is already delivered when its entry marker is reached:
root offers were installed initially, and every other entering edge comes
from a strictly earlier, exactly emitted physical vertex. -/
theorem ownerIdeal_offer_posted (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st)
    (hR : ∀ v, OwnerOfferPosted D cert hmst I st v (auxR D cert v))
    (hroot : ∀ e ∈ (auxGraph D cert).adj (auxRoot D cert),
      OwnerOfferPosted D cert hmst I st (ownerExitHead D cert (auxRoot D cert) e)
        ((auxGraph D cert).w e))
    (a : Fin I.A) (x : Fin (I.bundle a).cap.D.N) (d : ℝ)
    (hoffer : (x,d) ∈ ownerIdealOffers D cert hmst I a)
    (htight : d = J_aux D cert ((I.bundle a).cap.D.proj x))
    (hentry : ∀ hv : (I.bundle a).cap.D.proj x ≠ auxRoot D cert,
      (ownerMarkerOrder D cert hmst I).idxOf
        (cellStartMarker D cert hv (J_aux_sandwich D cert hmst _).2.1) ≤ I.markerOrder.idxOf m) :
    OwnerOfferPosted D cert hmst I st ((I.bundle a).cap.D.proj x) d := by
  classical
  obtain ⟨v,rfl,hd⟩ := ownerIdeal_offer_cases D cert hmst I a x d hoffer
  rw [ownerIdeal_native_proj] at htight hentry ⊢
  let physical := atomVertProj D cert (I.rep a) v
  have hv : physical ≠ auxRoot D cert :=
    ((atom_properties D cert hmst (I.rep_nonroot a)).1 physical
      (atomVertProj_mem D cert (I.rep a) v)).1
  rcases hd with hd | ⟨e,he,hnot,hd⟩
  · rw [hd]
    exact hR _
  · let u := ownerExitHead D cert physical e
    have hs : (auxGraph D cert).toMultigraph.EdgeStep u physical e :=
      (auxGraph D cert).toMultigraph.edgeStep_symm (ownerExitHead_step D cert he)
    have hhead : ownerExitHead D cert u e = physical := head_eq_of_step D cert hs
    have he_u : e ∈ (auxGraph D cert).adj u := by
      apply ((auxGraph D cert).adj_mem u e).mpr
      rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    by_cases hu : u = auxRoot D cert
    · have hinit := hroot e (hu ▸ he_u)
      have hheadroot : ownerExitHead D cert (auxRoot D cert) e = physical := hu ▸ hhead
      rw [hheadroot] at hinit
      have hdroot : d = (auxGraph D cert).w e := by
        rw [hd]
        change J_aux D cert u + (auxGraph D cert).w e = _
        rw [hu,auxRoot,J_aux_rootA]
        ring
      rw [hdroot]
      exact hinit
    · have hret := chronology_tight_retained D cert hmst hu hv hs hnot
        (show J_aux D cert u + (auxGraph D cert).w e = J_aux D cert physical from hd.symm.trans htight)
      have htime : J_aux D cert u + (auxGraph D cert).w e = J_aux D cert physical :=
        hd.symm.trans htight
      have horder0 := (ownerMarkerOrder_retained D cert hmst I hret).1
      have horder : (ownerMarkerOrder D cert hmst I).idxOf
          (cellStartMarker D cert hu (J_aux_sandwich D cert hmst u).2.1) <
          (ownerMarkerOrder D cert hmst I).idxOf
          (cellStartMarker D cert hv (J_aux_sandwich D cert hmst physical).2.1) := by
        simpa only [htime] using horder0
      have hprev : (ownerMarkerOrder D cert hmst I).idxOf
          (cellStartMarker D cert hu (J_aux_sandwich D cert hmst u).2.1) < I.markerOrder.idxOf m :=
        lt_of_lt_of_le horder (hentry hv)
      obtain ⟨sourceAtom,sourceState,sourceCopy,hloaded,hproj,hemitted⟩ := hbefore u hu hprev
      have hposted := hexit sourceAtom sourceState hloaded sourceCopy (J_aux D cert u) hemitted
      rw [hproj] at hposted
      have hcheck : (checkOwnerExit D cert I.exitIndex u e (J_aux D cert u)).val = some (physical,d) := by
        rw [checkOwnerExit_val D cert I.exitIndex u e (J_aux D cert u) he_u,hhead,if_pos hret]
        rw [hd]
      exact hposted e he_u physical d hcheck
end SSSP.Auxiliary
