import SSSP.Auxiliary.OwnerBaseOffers
import SSSP.Auxiliary.OwnerWitnessAvailability
import SSSP.Auxiliary.OwnerInitialSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The initialized key at every atom's position is bounded by its genuine
preinstalled representative radius. -/
theorem ownerInitialize_familyKey_le_radius (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    (ownerInitialize D cert hmst I).val.familyKeys (I.familyOf a) (I.familyPos a) ≤
      (auxR D cert (I.rep a) : WithTop ℝ) := by
  classical
  let st := (ownerInitialize D cert hmst I).val
  obtain ⟨s,hs⟩ := (ownerInitialize_storageReady D cert hmst I).local_present a
  have hmem : I.rep a ∈ atomOf D cert (I.rep a) := by
    exact self_mem_atomOf D cert (I.rep a)
  let v := atomVertIdx D cert (I.rep a) (I.rep a) hmem
  have hbase := (ownerInitialize_baseOffersPosted D cert hmst I).1 (I.rep a)
  have hbase' : OwnerOfferPosted D cert hmst I st (atomVertProj D cert (I.rep a) v)
      (auxR D cert (I.rep a)) := by
    simpa only [v,atomVertProj_atomVertIdx] using hbase
  have hnative := ownerOfferPosted_native_local D cert hmst I st a v
    (auxR D cert (I.rep a)) hbase' s hs
  have ht : s.tent ((I.bundle a).cap.nativeEntry v) ≤ (auxR D cert (I.rep a) : WithTop ℝ) :=
    hnative.resolve_left (by
      intro h
      exact h (ownerInitialize_emitted_top D cert hmst I a s hs _))
  have hlower := ownerInitialize_pendingLower D cert hmst I a
    (by rw [ownerInitialize_registered]) s hs ((I.bundle a).cap.nativeEntry v)
  exact hlower.trans ht

/-- Family horizon dominates every member's radius, using its actual family
identity and the nonnegative computed atom-tree weight. -/
theorem ownerIndex_radius_le_familyHorizon (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    auxR D cert (I.rep a) ≤
      familyHorizon D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2 := by
  have hm := ownerIndex_rep_mem_family D cert hmst I a
  have hne : (familyAtoms D cert (I.familyID (I.familyOf a)).1 (I.familyID (I.familyOf a)).2).Nonempty := ⟨_,hm⟩
  rw [familyHorizon,dif_pos hne]
  exact (le_add_of_nonneg_right (atomTreeWeight_nonneg D cert (I.rep a))).trans
    (Finset.le_sup' (f := fun r => auxR D cert r + atomTreeWeight D cert r) hm)

/-- A finite initial lease is present at every position of each actual family. -/
theorem ownerInitialize_familyKey_le_horizon (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (p : Fin (I.familySize f)) :
    (ownerInitialize D cert hmst I).val.familyKeys f p ≤
      (familyHorizon D cert (I.familyID f).1 (I.familyID f).2 : WithTop ℝ) := by
  have hr := ownerInitialize_familyKey_le_radius D cert hmst I (I.familyOrder f p)
  rw [ownerFamily_key_order] at hr
  have hh := ownerIndex_radius_le_familyHorizon D cert hmst I (I.familyOrder f p)
  rw [I.familyOf_order] at hh
  exact hr.trans (WithTop.coe_le_coe.mpr hh)
end SSSP.Auxiliary
