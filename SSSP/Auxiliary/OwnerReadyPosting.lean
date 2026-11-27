import SSSP.Auxiliary.OwnerChronologicalPosting
import SSSP.Auxiliary.OwnerPostingLocality
import SSSP.Auxiliary.OwnerCellReady
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerReadyFor (I : OwnerSchedulerIndex D cert hmst) (eligible : Fin I.A → Prop)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a, eligible a → ∀ s, st.localState a = some s → OwnerCellReady D cert hmst I a (clock a) (st.deadline a) s

theorem ownerPostPending_readyFor (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hready : OwnerReadyFor D cert hmst I eligible clock st)
    (hfeas : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤ (value : WithTop ℝ))
    (htime : ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ value) :
    OwnerReadyFor D cert hmst I eligible clock (ownerPostPending D cert hmst I v value st).val := by
  intro a ha s hs
  have hd := ownerPostPending_deadline D cert hmst I v value st
  rw [hd]
  by_cases hv : v ≠ auxRoot D cert
  · by_cases heq : a = I.atomOfVertex v hv
    · subst a
      obtain ⟨old,hold⟩ := hr.local_present (I.atomOfVertex v hv)
      have hslot := ownerPostPending_target_localState D cert hmst I v hv value st old hold
      have heq : s = (decreaseLeaf (I.native v hv) (value : WithTop ℝ) old).val :=
        Option.some.inj (hs.symm.trans hslot)
      subst s
      apply ownerCellReady_decrease D cert hmst I _ _ _ old (hready _ ha old hold) (I.native v hv) value (htime hv)
      simpa only [I.native_proj] using hfeas
    · have hsold : st.localState a = some s := by
        rwa [ownerPostPending_other_localState D cert hmst I v value st a (fun _ => heq)] at hs
      exact hready a ha s hsold
  · have hroot : v = auxRoot D cert := not_ne_iff.mp hv
    subst v
    rw [ownerPostPending_root] at hs
    exact hready a ha s hs

theorem ownerPostOfferList_readyFor (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hready : OwnerReadyFor D cert hmst I eligible clock st)
    (hf : ∀ v value, (v,value) ∈ offers → targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤ (value : WithTop ℝ))
    (ht : ∀ v value, (v,value) ∈ offers → ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ value) :
    OwnerReadyFor D cert hmst I eligible clock (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hready
  | cons p rest ih =>
    have hm : p ∈ p::rest := List.mem_cons_self ..
    exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr)
      (ownerPostPending_readyFor D cert hmst I eligible clock _ _ st hr hready (hf _ _ hm) (ht _ _ hm))
      (fun v value h => hf v value (List.mem_cons_of_mem _ h))
      (fun v value h => ht v value (List.mem_cons_of_mem _ h))

/-- Actual retained-exit posting preserves the next-cell invariants of every
still-eligible receiving atom, with no constraint on discarded local contexts. -/
theorem ownerProcessEmissionLog_readyFor (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (hclock : OwnerClockProvenance D cert hmst I current clock)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (a : Fin I.A) (hfamily : I.familyOf a = source.family)
    (events : EmissionLog (I.bundle a).cap.D)
    (hwindow : ∀ x d, (x,d) ∈ events → source.left ≤ d ∧ d < source.right)
    (hfeas : ∀ x d, (x,d) ∈ events → targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (d : WithTop ℝ))
    (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) (hready : OwnerReadyFor D cert hmst I eligible clock st) :
    OwnerReadyFor D cert hmst I eligible clock (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hready
  | cons event rest ih =>
    rcases event with ⟨x,d⟩
    have hm : (x,d) ∈ (x,d)::rest := List.mem_cons_self ..
    have hd := hwindow x d hm
    have hsfamily : ∀ hu : (I.bundle a).cap.D.proj x ≠ auxRoot D cert,
        I.familyOf (I.atomOfVertex ((I.bundle a).cap.D.proj x) hu) = source.family :=
      fun hu => (congrArg I.familyOf (ownerIndex_atomOf_localCopy D cert hmst I a x hu)).trans hfamily
    have htimes := ownerScanExits_clock_bound D cert hmst I hc current clock hclock
      ((I.bundle a).cap.D.proj x) d source hsource hsfamily hd.1 hd.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ h => h)
      [] (by intro v z h; cases h)
    have hvalues := scanOwnerExits_offers_feasible D cert I.exitIndex [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) d (hfeas x d hm)
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ h => h)
      [] (by intro v z h; cases h)
    exact ih (fun x d h => hwindow x d (List.mem_cons_of_mem _ h))
      (fun x d h => hfeas x d (List.mem_cons_of_mem _ h)) _
      (ownerPostOfferList_storageReady D cert hmst I _ st hr)
      (ownerPostOfferList_readyFor D cert hmst I eligible clock _ st hr hready hvalues htimes)

end SSSP.Auxiliary
