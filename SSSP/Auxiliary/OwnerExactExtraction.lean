import SSSP.Auxiliary.OwnerIdealAvailability
import SSSP.Auxiliary.OwnerSchedulerFeasibility
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerExtractCopies_mono (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (s : OwnerLocalState D cert hmst I a) (xs : List (Fin (I.bundle a).cap.D.N))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ) :
    (ownerExtractCopies D cert hmst I a s xs arr).val ≤ arr := by
  induction xs generalizing arr with
  | nil => exact le_refl _
  | cons x rest ih =>
    simp only [ownerExtractCopies,Comp.bind_val',Comp.emitN_val,Comp.emit_val,KeyEntry.compWithTopMin_val]
    apply (ih _).trans
    intro v
    by_cases hv : v = (I.bundle a).cap.D.proj x
    · subst v
      rw [Function.update_self]
      exact min_le_left _ _
    · rw [Function.update_of_ne hv]

theorem ownerExtractCopies_le_member (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (s : OwnerLocalState D cert hmst I a) (xs : List (Fin (I.bundle a).cap.D.N))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ) (x : Fin (I.bundle a).cap.D.N) (hx : x ∈ xs) :
    (ownerExtractCopies D cert hmst I a s xs arr).val ((I.bundle a).cap.D.proj x) ≤ s.emitted x := by
  induction xs generalizing arr with
  | nil => cases hx
  | cons y rest ih =>
    simp only [ownerExtractCopies,Comp.bind_val',Comp.emitN_val,Comp.emit_val,KeyEntry.compWithTopMin_val]
    rcases List.mem_cons.mp hx with heq | hmem
    · subst y
      exact (ownerExtractCopies_mono D cert hmst I a s rest _ _).trans
        (by rw [Function.update_self]; exact min_le_right _ _)
    · exact ih _ hmem

theorem ownerExtractAtoms_mono (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (as : List (Fin I.A))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ) :
    (ownerExtractAtoms D cert hmst I st as arr).val ≤ arr := by
  induction as generalizing arr with
  | nil => exact le_refl _
  | cons a rest ih =>
    simp only [ownerExtractAtoms,Comp.bind_val',Comp.emit_val]
    cases hs : st.localState a with
    | none => exact ih arr
    | some s =>
      simp only [Comp.bind_val']
      exact (ih _).trans (ownerExtractCopies_mono D cert hmst I a s _ arr)

theorem ownerExtractAtoms_le_copy (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (as : List (Fin I.A))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ) (a : Fin I.A) (ha : a ∈ as)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (x : Fin (I.bundle a).cap.D.N) :
    (ownerExtractAtoms D cert hmst I st as arr).val ((I.bundle a).cap.D.proj x) ≤ s.emitted x := by
  induction as generalizing arr with
  | nil => cases ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with heq | hmem
    · subst b
      simp only [ownerExtractAtoms,Comp.bind_val',Comp.emit_val,hs]
      exact (ownerExtractAtoms_mono D cert hmst I st rest _ _).trans
        (ownerExtractCopies_le_member D cert hmst I a s _ arr x (List.mem_finRange _))
    · simp only [ownerExtractAtoms,Comp.bind_val',Comp.emit_val]
      cases hb : st.localState b with
      | none => exact ih arr hmem
      | some other =>
        simp only [Comp.bind_val']
        exact ih _ hmem

/-- Minima over actual emitted copies recover every physical distance once
physical coverage and feasibility have been established by the scheduler. -/
theorem ownerExtractAtoms_exact (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hphysical : ∀ v, v ≠ auxRoot D cert → OwnerPhysicalEmitted D cert hmst I st v)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    (ownerExtractAtoms D cert hmst I st (List.finRange I.A) (fun _ => ⊤)).val v =
      (J_aux D cert v : WithTop ℝ) := by
  apply le_antisymm
  · obtain ⟨a,s,x,hs,hproj,hem⟩ := hphysical v hv
    have hle := ownerExtractAtoms_le_copy D cert hmst I st (List.finRange I.A) (fun _ => ⊤)
      a (List.mem_finRange _) s hs x
    rwa [hproj,hem] at hle
  · have hlow := ownerExtractAtoms_feasible D cert hmst I [(auxRoot D cert,0)] st hf
      (List.finRange I.A) (fun _ => ⊤) (fun _ => le_top) v
    simpa only [ownerRoot_targetDist D cert] using hlow

/-- Exactness of the actual extraction phase of the initialized, executed
scheduler. The hypotheses concern its concrete final state. -/
theorem ownerDistancesWithIndex_exact_of_final (I : OwnerSchedulerIndex D cert hmst)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val)
    (hphysical : ∀ v, v ≠ auxRoot D cert → OwnerPhysicalEmitted D cert hmst I
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val v) :
    (ownerDistancesWithIndex D cert hmst I).val = fun v => (J_aux D cert v : WithTop ℝ) := by
  funext v
  simp only [ownerDistancesWithIndex,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
  by_cases hv : v = auxRoot D cert
  · subst v
    simp only [auxRoot,J_aux_rootA]
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne hv]
    exact ownerExtractAtoms_exact D cert hmst I _ hf hphysical v hv
end SSSP.Auxiliary
