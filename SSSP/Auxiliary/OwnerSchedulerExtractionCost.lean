import SSSP.Auxiliary.OwnerSchedulerCore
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
      7 * (as.map (fun a => (I.bundle a).cap.D.N)).sum := by
  induction as generalizing arr with
  | nil => simp [ownerExtractAtoms]
  | cons a rest ih =>
    simp only [ownerExtractAtoms,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons,List.map_cons,List.sum_cons]
    cases hs : st.localState a with
    | none =>
      change 1 + (ownerExtractAtoms D cert hmst I st rest arr).cost ≤ _
      have hr := ih arr
      omega
    | some s =>
      simp only [Comp.bind_cost',ownerExtractCopies_cost,List.length_finRange]
      have hr := ih (ownerExtractCopies D cert hmst I a s (List.finRange (I.bundle a).cap.D.N) arr).val
      omega

/-- This is a closed reduction for the actual final driver: all remaining work
is initialization plus the actual marker scheduler, followed by one linear
scan of all local copy arrays and the root assignment. -/
 theorem ownerDistancesWithIndex_cost_decomposition (I : OwnerSchedulerIndex D cert hmst) :
    (ownerDistancesWithIndex D cert hmst I).cost ≤
      (ownerInitialize D cert hmst I).cost +
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).cost +
      (auxGraph D cert).n + I.A + 7 * ∑ a : Fin I.A, (I.bundle a).cap.D.N + 2 := by
  let init := ownerInitialize D cert hmst I
  let run := ownerRunMarkers D cert hmst I I.markerOrder init.val
  have he := ownerExtractAtoms_cost D cert hmst I run.val (List.finRange I.A) (fun _ => ⊤)
  have hsum : ((List.finRange I.A).map (fun a => (I.bundle a).cap.D.N)).sum =
      ∑ a : Fin I.A, (I.bundle a).cap.D.N := by
    simpa only [List.ofFn_eq_map] using (List.sum_ofFn (f := fun a : Fin I.A => (I.bundle a).cap.D.N))
  rw [hsum,List.length_finRange] at he
  simp only [ownerDistancesWithIndex,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
    Comp.emit_cost,Comp.emit_val]
  dsimp only [init,run] at he
  omega
end SSSP.Auxiliary
