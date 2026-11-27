import SSSP.Auxiliary.OwnerPostedOffers
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerBaseOffersPosted (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  (∀ v, OwnerOfferPosted D cert hmst I st v (auxR D cert v)) ∧
    (∀ e ∈ (auxGraph D cert).adj (auxRoot D cert),
      OwnerOfferPosted D cert hmst I st (ownerExitHead D cert (auxRoot D cert) e) ((auxGraph D cert).w e))

theorem ownerSeedUpperBounds_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact OwnerStateDecrease.refl D cert hmst I st
  | cons v rest ih =>
    exact OwnerStateDecrease.trans D cert hmst I (ownerPostPending_stateDecrease D cert hmst I _ _ st) (ih _)

theorem ownerSeedRootEdges_cons_val (I : OwnerSchedulerIndex D cert hmst)
    (e : Fin (auxGraph D cert).m) (rest : List (Fin (auxGraph D cert).m))
    (st : OwnerSchedulerState D cert hmst I) :
    (ownerSeedRootEdges D cert hmst I (e::rest) st).val =
      (ownerSeedRootEdges D cert hmst I rest
        (ownerPostPending D cert hmst I (ownerExitHead D cert (auxRoot D cert) e) ((auxGraph D cert).w e) st).val).val := by
  classical
  by_cases hforward : (auxGraph D cert).u e = auxRoot D cert <;>
    simp [ownerSeedRootEdges,ownerExitHead,hforward,Comp.bind_val',Comp.emitN_val,Comp.emit_val]

theorem ownerSeedRootEdges_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact OwnerStateDecrease.refl D cert hmst I st
  | cons e rest ih =>
    rw [ownerSeedRootEdges_cons_val]
    exact OwnerStateDecrease.trans D cert hmst I (ownerPostPending_stateDecrease D cert hmst I _ _ st) (ih _)

theorem ownerSeedUpperBounds_delivered (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    ∀ v ∈ vs, OwnerOfferPosted D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val v (I.exitIndex.upper v) := by
  induction vs generalizing st with
  | nil => intro v hv; cases hv
  | cons u rest ih =>
    intro v hv
    rcases List.mem_cons.mp hv with heq | hv
    · subst v
      exact ownerOfferPosted_mono D cert hmst I (ownerSeedUpperBounds_stateDecrease D cert hmst I rest _)
        (ownerPostPending_delivered D cert hmst I u (I.exitIndex.upper u) st hr)
    · exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr) v hv

theorem ownerSeedRootEdges_delivered (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    ∀ e ∈ es, OwnerOfferPosted D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val
      (ownerExitHead D cert (auxRoot D cert) e) ((auxGraph D cert).w e) := by
  induction es generalizing st with
  | nil => intro e he; cases he
  | cons e rest ih =>
    rw [ownerSeedRootEdges_cons_val]
    intro e' he'
    rcases List.mem_cons.mp he' with heq | he'
    · subst e'
      exact ownerOfferPosted_mono D cert hmst I (ownerSeedRootEdges_stateDecrease D cert hmst I rest _)
        (ownerPostPending_delivered D cert hmst I _ _ st hr)
    · exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr) e' he'

/-- The actual initializer installs all owner-tree and direct-root offers. -/
theorem ownerInitialize_baseOffersPosted (I : OwnerSchedulerIndex D cert hmst) :
    OwnerBaseOffersPosted D cert hmst I (ownerInitialize D cert hmst I).val := by
  let st0 := ownerEmptyState D cert hmst I
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A) st0).val
  let st2 := (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1).val
  let st3 := (ownerSeedUpperBounds D cert hmst I (List.finRange (auxGraph D cert).n) st2).val
  have hl := ownerInitializeLocals_slots D cert hmst I (List.finRange I.A) st0
  have hf := ownerInitializeFamilies_slots D cert hmst I (List.finRange I.F) st1
  have hr : OwnerStorageReady D cert hmst I st2 := by
    constructor
    · intro a
      dsimp only [st2]
      rw [hf.2.2]
      exact hl.1 a (List.mem_finRange a)
    · intro f
      exact hf.1 f (List.mem_finRange f)
  have hr3 : OwnerStorageReady D cert hmst I st3 := ownerSeedUpperBounds_storageReady D cert hmst I _ st2 hr
  constructor
  · intro v
    have hp := ownerSeedUpperBounds_delivered D cert hmst I (List.finRange (auxGraph D cert).n) st2 hr v (List.mem_finRange v)
    rw [I.exitIndex.upper_eq] at hp
    exact ownerOfferPosted_mono D cert hmst I (ownerSeedRootEdges_stateDecrease D cert hmst I _ st3) hp
  · exact ownerSeedRootEdges_delivered D cert hmst I _ st3 hr3

end SSSP.Auxiliary
