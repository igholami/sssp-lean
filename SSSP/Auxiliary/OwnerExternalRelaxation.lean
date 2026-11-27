import SSSP.Auxiliary.OwnerPostedOffers
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerExitsPosted (I : OwnerSchedulerIndex D cert hmst) (st : OwnerSchedulerState D cert hmst I)
    (u : Fin (auxGraph D cert).n) (d : ℝ) : Prop :=
  ∀ e ∈ (auxGraph D cert).adj u, ∀ v value,
    (checkOwnerExit D cert I.exitIndex u e d).val = some (v,value) →
      OwnerOfferPosted D cert hmst I st v value

/-- Every permanently emitted state has posted all of its retained physical
outside exits, in addition to the local arcs covered by StructInv.emit_relaxed. -/
def OwnerExternalRelaxed (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a s, st.localState a = some s → ∀ x (d : ℝ), s.emitted x = (d : WithTop ℝ) →
    OwnerExitsPosted D cert hmst I st ((I.bundle a).cap.D.proj x) d

theorem ownerExitsPosted_mono (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateDecrease D cert hmst I st st')
    {u : Fin (auxGraph D cert).n} {d : ℝ} (hp : OwnerExitsPosted D cert hmst I st u d) :
    OwnerExitsPosted D cert hmst I st' u d := by
  intro e he v value hc
  exact ownerOfferPosted_mono D cert hmst I h (hp e he v value hc)

theorem ownerScanExits_posted (I : OwnerSchedulerIndex D cert hmst)
    (u : Fin (auxGraph D cert).n) (d : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerExitsPosted D cert hmst I
      (ownerPostOfferList D cert hmst I
        (scanOwnerExits D cert I.exitIndex u d ((auxGraph D cert).adj u) []).val st).val u d := by
  intro e he v value hc
  apply ownerPostOfferList_delivered D cert hmst I _ st hr v value
  rw [scanOwnerExits_val]
  apply List.mem_append.mpr
  left
  apply List.mem_reverse.mpr
  exact List.mem_filterMap.mpr ⟨e,he,hc⟩

theorem ownerProcessEmissionLog_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact OwnerStateDecrease.refl D cert hmst I st
  | cons event rest ih =>
    exact OwnerStateDecrease.trans D cert hmst I
      (ownerPostOfferList_stateDecrease D cert hmst I _ st) (ih _)

/-- Every event actually consumed by the incremental log loop has all retained
exits posted in the final state, including offers processed before later events. -/
theorem ownerProcessEmissionLog_posted (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    ∀ x d, (x,d) ∈ events → OwnerExitsPosted D cert hmst I
      (ownerProcessEmissionLog D cert hmst I a events st).val ((I.bundle a).cap.D.proj x) d := by
  induction events generalizing st with
  | nil => intro x d hm; cases hm
  | cons event rest ih =>
    intro x d hm
    rcases List.mem_cons.mp hm with hp | hp
    · cases hp
      exact ownerExitsPosted_mono D cert hmst I
        (ownerProcessEmissionLog_stateDecrease D cert hmst I a rest _)
        (ownerScanExits_posted D cert hmst I _ d st hr)
    · exact ih _ (ownerPostOfferList_storageReady D cert hmst I _ st hr) x d hp

end SSSP.Auxiliary
