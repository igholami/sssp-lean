import SSSP.Auxiliary.OwnerSchedulerResource
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerExtractCopies_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (s : OwnerLocalState D cert hmst I a)
    (xs : List (Fin (I.bundle a).cap.D.N)) (arr : Fin (auxGraph D cert).n → WithTop ℝ) :
    (ownerExtractCopies D cert hmst I a s xs arr).cost = 7 * xs.length := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x rest ih =>
    simp only [ownerExtractCopies,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
      Comp.emit_cost,Comp.emit_val,KeyEntry.compWithTopMin_cost,ih,List.length_cons]
    omega

theorem ownerExtractAtoms_cost (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (as : List (Fin I.A))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ) :
    (ownerExtractAtoms D cert hmst I st as arr).cost ≤ as.length +
      7 * (as.map fun a => (I.bundle a).cap.D.N).sum := by
  induction as generalizing arr with
  | nil => exact le_refl _
  | cons a rest ih =>
    cases hs : st.localState a with
    | none =>
      have h := ih arr
      simp only [ownerExtractAtoms,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,hs,
        List.length_cons,List.map_cons,List.sum_cons]
      omega
    | some s =>
      have h := ih (ownerExtractCopies D cert hmst I a s (List.finRange (I.bundle a).cap.D.N) arr).val
      simp only [ownerExtractAtoms,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,hs,
        ownerExtractCopies_cost,List.length_finRange,List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem ownerExtractAtoms_all_cost (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (arr : Fin (auxGraph D cert).n → WithTop ℝ) :
    (ownerExtractAtoms D cert hmst I st (List.finRange I.A) arr).cost ≤ 29 * G.n := by
  have h := ownerExtractAtoms_cost D cert hmst I st (List.finRange I.A) arr
  have hn := (ownerIndex_localSizes D cert hmst I).1
  have ha := ownerIndex_A_le D cert hmst I
  have he : ((List.finRange I.A).map fun a => (I.bundle a).cap.D.N).sum =
      ∑ a : Fin I.A, (I.bundle a).cap.D.N := by
    have hs : (List.ofFn (fun a : Fin I.A => (I.bundle a).cap.D.N)).sum = ∑ a : Fin I.A, (I.bundle a).cap.D.N := List.sum_ofFn
    simpa only [List.ofFn_eq_map] using hs
  rw [List.length_finRange,he] at h
  omega

theorem ownerTotalResource_nonneg (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st cuts ghost) :
    0 ≤ ownerTotalResource D cert hmst I st ghost := by
  have hp := ownerSchedulerPotential_nonneg D cert hmst I st cuts ghost hl
  have he : 0 ≤ ownerExitResource D cert hmst I st := by
    apply Finset.sum_nonneg
    intro a ha
    cases hs : st.localState a with
    | none => exact le_refl _
    | some s =>
      dsimp only [ownerLocalExitResource,ownerEmissionBudget]
      exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  unfold ownerTotalResource
  positivity
end SSSP.Auxiliary
