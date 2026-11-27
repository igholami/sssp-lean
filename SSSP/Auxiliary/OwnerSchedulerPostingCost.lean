import SSSP.Auxiliary.OwnerSchedulerPotential
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 theorem ownerPostOfferList_localCostInv (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (h : OwnerLocalCostInv D cert hmst I st lcuts ghost) :
    OwnerLocalCostInv D cert hmst I (ownerPostOfferList D cert hmst I offers st).val lcuts ghost := by
  induction offers generalizing st with
  | nil => exact h
  | cons offer rest ih => exact ih _ (ownerPostPending_localCostInv D cert hmst I _ _ st lcuts ghost h)

/-- Actual postings telescope both the family SFM resource and all local
hierarchy potentials, with no initialization or split budgets inserted. -/
 theorem ownerPostOfferList_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    ((ownerPostOfferList D cert hmst I offers st).cost : ℝ) +
      ownerSchedulerPotential D cert hmst I (ownerPostOfferList D cert hmst I offers st).val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 16000 * (offers.length : ℝ) := by
  induction offers generalizing st with
  | nil => simp [ownerPostOfferList]
  | cons offer rest ih =>
    have hpost := ownerPostPending_amortized_cost D cert hmst I offer.1 offer.2 st lcuts ghost hl fcuts hf
    have hrest := ih (ownerPostPending D cert hmst I offer.1 offer.2 st).val
      (ownerPostPending_localCostInv D cert hmst I _ _ st lcuts ghost hl)
      (ownerPostPending_familySFMInv D cert hmst I _ _ st fcuts hf)
    simp only [ownerPostOfferList,Comp.bind_cost',Comp.bind_val',Nat.cast_add,List.length_cons,Nat.cast_one]
    linarith

 theorem ownerProcessEmissionLog_localCostInv (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (h : OwnerLocalCostInv D cert hmst I st lcuts ghost) :
    OwnerLocalCostInv D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val lcuts ghost := by
  induction events generalizing st with
  | nil => exact h
  | cons event rest ih => exact ih _ (ownerPostOfferList_localCostInv D cert hmst I _ st lcuts ghost h)

/-- The full exit scan and all native decreases telescope the actual scheduler
potential. The remaining charge is exactly linear in emitted-copy adjacency. -/
 theorem ownerProcessEmissionLog_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    ((ownerProcessEmissionLog D cert hmst I a events st).cost : ℝ) +
      ownerSchedulerPotential D cert hmst I (ownerProcessEmissionLog D cert hmst I a events st).val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost +
        16043 * ((events.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum : ℕ) := by
  induction events generalizing st with
  | nil => simp [ownerProcessEmissionLog]
  | cons event rest ih =>
    let scan := scanOwnerExits D cert I.exitIndex ((I.bundle a).cap.D.proj event.1) event.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)) []
    have hscan : (scan.cost : ℝ) ≤ 43 * (((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)).length : ℝ) := by
      exact_mod_cast scanOwnerExits_cost_le D cert I.exitIndex ((I.bundle a).cap.D.proj event.1) event.2
        ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)) []
    have hlen : (scan.val.length : ℝ) ≤ (((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)).length : ℝ) := by
      have hh : scan.val.length ≤ ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)).length := by
        rw [scanOwnerExits_val]
        simp only [List.length_append,List.length_reverse,List.length_nil,add_zero]
        exact List.length_filterMap_le _ _
      exact_mod_cast hh
    have hpost := ownerPostOfferList_amortized_cost D cert hmst I scan.val st lcuts ghost hl fcuts hf
    have hrest := ih (ownerPostOfferList D cert hmst I scan.val st).val
      (ownerPostOfferList_localCostInv D cert hmst I _ st lcuts ghost hl)
      (ownerPostOfferList_familySFMInv D cert hmst I _ st fcuts hf)
    dsimp only [scan] at hscan hlen hpost hrest
    simp only [ownerProcessEmissionLog,Comp.bind_cost',Comp.bind_val',Nat.cast_add,List.map_cons,List.sum_cons]
    linarith
end SSSP.Auxiliary
