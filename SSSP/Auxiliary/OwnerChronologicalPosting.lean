import SSSP.Auxiliary.OwnerChronologicalFrontier
import SSSP.Auxiliary.OwnerPendingInvariant
import SSSP.Auxiliary.OwnerNativeIndex
import SSSP.Evaluation.LoggedWindow
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerPostOfferList_cleanFrontiers (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (offers : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerCleanFrontiers D cert hmst I clock st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (ht : ∀ v d, (v,d) ∈ offers → ∀ hv : v ≠ auxRoot D cert,
      clock (I.atomOfVertex v hv) ≤ d) :
    OwnerCleanFrontiers D cert hmst I clock (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hc
  | cons offer rest ih =>
    exact ih _ (ownerPostPending_cleanFrontiers D cert hmst I clock _ _ st hc hs
      (ht offer.1 offer.2 (List.mem_cons_self ..)))
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)
      (fun v d hm => ht v d (List.mem_cons_of_mem _ hm))

theorem ownerScanExits_clock_bound (I : OwnerSchedulerIndex D cert hmst)
    (ha : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    (u : Fin (auxGraph D cert).n) (d : ℝ)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (hsfamily : ∀ hu : u ≠ auxRoot D cert, I.familyOf (I.atomOfVertex u hu) = source.family)
    (hlo : source.left ≤ d) (hhi : d < source.right)
    (es : List (Fin (auxGraph D cert).m)) (hes : ∀ e ∈ es, e ∈ (auxGraph D cert).adj u)
    (offers : List (Fin (auxGraph D cert).n × ℝ))
    (hoff : ∀ v z, (v,z) ∈ offers → ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ z) :
    ∀ v z, (v,z) ∈ (scanOwnerExits D cert I.exitIndex u d es offers).val →
      ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ z := by
  induction es generalizing offers with
  | nil => exact hoff
  | cons e rest ih =>
    simp only [scanOwnerExits,Comp.bind_val']
    cases hcheck : (checkOwnerExit D cert I.exitIndex u e d).val with
    | none => exact ih (fun e he => hes e (List.mem_cons_of_mem _ he)) offers hoff
    | some p =>
      simp only [Comp.bind_val',Comp.emit_val]
      apply ih (fun e he => hes e (List.mem_cons_of_mem _ he)) (p::offers)
      intro v z hm hv
      rcases List.mem_cons.mp hm with hp | hp
      · cases hp
        exact ownerCheckExit_clock_bound D cert hmst I ha current clock hclock u e d
          (hes e (List.mem_cons_self ..)) source hsource hsfamily hlo hhi v z hv hcheck
      · exact hoff v z hp hv

/-- Actual incremental log consumption preserves every receiver's clipping
frontier, including external offers generated after earlier families at this marker. -/
theorem ownerProcessEmissionLog_chronological (I : OwnerSchedulerIndex D cert hmst)
    (ha : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (a : Fin I.A) (hfamily : I.familyOf a = source.family)
    (events : EmissionLog (I.bundle a).cap.D)
    (hevents : ∀ x d, (x,d) ∈ events → source.left ≤ d ∧ d < source.right)
    (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerCleanFrontiers D cert hmst I clock st) (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerCleanFrontiers D cert hmst I clock (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hc
  | cons event rest ih =>
    rcases event with ⟨x,d⟩
    have hd := hevents x d (List.mem_cons_self ..)
    have hsfamily : ∀ hu : (I.bundle a).cap.D.proj x ≠ auxRoot D cert,
        I.familyOf (I.atomOfVertex ((I.bundle a).cap.D.proj x) hu) = source.family := by
      intro hu
      exact (congrArg I.familyOf (ownerIndex_atomOf_localCopy D cert hmst I a x hu)).trans hfamily
    have hoff := ownerScanExits_clock_bound D cert hmst I ha current clock hclock
      ((I.bundle a).cap.D.proj x) d source hsource hsfamily hd.1 hd.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ he => he)
      [] (by intro v z hm; cases hm)
    exact ih (fun x d hm => hevents x d (List.mem_cons_of_mem _ hm)) _
      (ownerPostOfferList_cleanFrontiers D cert hmst I clock _ st hc hs hoff)
      (ownerPostOfferList_localStructural D cert hmst I _ st hs)

end SSSP.Auxiliary
