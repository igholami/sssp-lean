import SSSP.Auxiliary.OwnerSchedulerHistory
import SSSP.Auxiliary.OwnerCopyBounds
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Weighted registration work is conserved by the actual cursor: each chosen
atom consumes its own still-unregistered budget exactly once. -/
theorem ownerScanFamily_registration_accounting (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f))) (st : OwnerSchedulerState D cert hmst I)
    (cuts : Finset ℕ) (hp : FamilyPiecesValid cuts (doneRev.reverse ++ todo))
    (hb : OwnerFamilyRegistration D cert hmst I st f (doneRev.reverse ++ todo)) :
    ownerHistoryRegistrationWeight D cert hmst I weight (ownerScanFamily_history D cert hmst I f left right fuel todo st) +
      ownerUnregisteredWeight D cert hmst I weight (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2 =
      ownerUnregisteredWeight D cert hmst I weight st := by
  induction fuel generalizing doneRev todo st cuts with
  | zero => simp only [ownerScanFamily_history,ownerHistoryRegistrationWeight,ownerScanFamily,Comp.pure_val,zero_add]
  | succ fuel ih =>
    cases todo with
    | nil => simp only [ownerScanFamily_history,ownerHistoryRegistrationWeight,ownerScanFamily,Comp.pure_val,zero_add]
    | cons piece rest =>
      have hskip := ih (piece :: doneRev) rest st cuts
        (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
        (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb)
      cases piece with
      | unreg lo hi =>
        by_cases hlo : lo < I.familySize f
        · cases hslot : st.familySFM f with
          | none => simpa only [ownerScanFamily_history,ownerScanFamily,hlo,↓reduceDIte,hslot] using hskip
          | some sfm =>
            cases hdue : (checkDue left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val with
            | none => simpa only [ownerScanFamily_history,ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,
                ownerHistoryRegistrationWeight] using hskip
            | some z =>
              by_cases hidx : lo ≤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ∧
                  (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ≤ hi
              · let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
                let reg := (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st).val
                let cuts1 := familySplitCuts cuts lo hi key.idx.val
                have hp1 : FamilyPiecesValid cuts1 (doneRev.reverse ++ reg.1 ++ rest) := by
                  rw [ownerRegisterAtom_pieces]
                  exact hp.split_run key.idx hidx.1 hidx.2
                have hb1 : OwnerFamilyRegistration D cert hmst I reg.2 f (doneRev.reverse ++ reg.1 ++ rest) := by
                  rw [ownerRegisterAtom_pieces]
                  exact OwnerFamilyRegistration.of_registered_eq D cert hmst
                    (ownerFamilyRegistration_split_run D cert hmst I st f cuts doneRev.reverse rest lo hi key.idx hidx.1 hidx.2 hp hb)
                    (ownerRegisterAtom_registered D cert hmst I f right z lo hi key.idx st)
                have hnext := ih doneRev (reg.1 ++ rest) reg.2 cuts1
                  (by simpa only [List.append_assoc] using hp1) (by simpa only [List.append_assoc] using hb1)
                have hfalse := hb (.unreg lo hi) (List.mem_append_right _ (List.mem_cons_self ..)) key.idx hidx.1 hidx.2
                have hdrop := ownerRegistration_weight_drop D cert hmst I weight f right z lo hi key.idx st hfalse
                simp only [ownerScanFamily_history,ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,
                  true_and,↓reduceIte,ownerHistoryRegistrationWeight]
                dsimp only [reg,key] at hnext hdrop
                linarith
              · simpa only [ownerScanFamily_history,ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,
                  true_and,↓reduceIte,ownerHistoryRegistrationWeight] using hskip
        · simpa only [ownerScanFamily_history,ownerScanFamily,hlo,↓reduceDIte] using hskip
      | reg pos =>
        let st1 := (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val
        have hb1 : OwnerFamilyRegistration D cert hmst I st1 f (doneRev.reverse ++ .reg pos :: rest) :=
          OwnerFamilyRegistration.of_registered_eq D cert hmst hb (ownerVisitAtomCell_registered D cert hmst I _ _ _ st)
        have hkeep := ih (.reg pos :: doneRev) rest st1 cuts
          (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
          (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb1)
        have hsub : (doneRev.reverse ++ rest).Sublist (doneRev.reverse ++ .reg pos :: rest) :=
          (List.Sublist.cons (.reg pos) (List.Sublist.refl rest)).append_left _
        have hdrop := ih doneRev rest st1 cuts (hp.sublist hsub) (OwnerFamilyRegistration.sublist D cert hmst hb1 hsub)
        have hsame := ownerUnregisteredWeight_congr D cert hmst I weight st st1
          (ownerVisitAtomCell_registered D cert hmst I _ _ _ st)
        simp only [ownerScanFamily_history,ownerScanFamily,ownerHistoryRegistrationWeight,Comp.bind_val']
        split_ifs
        · exact hdrop.trans hsame
        · exact hkeep.trans hsame
 theorem ownerActivation_registration_accounting (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    ownerHistoryRegistrationWeight D cert hmst I weight (ownerActivation_history D cert hmst I cell st) +
      ownerUnregisteredWeight D cert hmst I weight (ownerRunActivation D cert hmst I cell st).val =
      ownerUnregisteredWeight D cert hmst I weight st := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := h
  have hh := ownerScanFamily_registration_accounting D cert hmst I weight cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st (cuts cell.family)
    (by simpa only [List.reverse_nil,List.nil_append] using hp cell.family)
    (by simpa only [List.reverse_nil,List.nil_append] using hb cell.family)
  have he := ownerUnregisteredWeight_congr D cert hmst I weight
    (ownerScanFamily D cert hmst I cell.family cell.left cell.right
      (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st).val.2
    (ownerRunActivation D cert hmst I cell st).val rfl
  change ownerHistoryRegistrationWeight D cert hmst I weight
    (ownerScanFamily_history D cert hmst I cell.family cell.left cell.right
      (4 * I.familySize cell.family + 2) (st.pieces cell.family) st) + _ = _
  rw [he]
  exact hh

 theorem ownerActivationList_registration_accounting (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (cells : List (OwnerFamilyActivation I.F)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    ownerHistoryRegistrationWeight D cert hmst I weight (ownerActivationList_history D cert hmst I cells st) +
      ownerUnregisteredWeight D cert hmst I weight (ownerRunActivationList D cert hmst I cells st).val =
      ownerUnregisteredWeight D cert hmst I weight st := by
  induction cells generalizing st with
  | nil => simp only [ownerActivationList_history,ownerHistoryRegistrationWeight,ownerRunActivationList,Comp.pure_val,zero_add]
  | cons cell rest ih =>
    have hh := ownerActivation_registration_accounting D cert hmst I weight cell st h
    have hr := ih (ownerRunActivation D cert hmst I cell st).val (ownerRunActivation_familyStateInv D cert hmst I cell st h)
    simp only [ownerActivationList_history,ownerHistoryRegistrationWeight_append,ownerRunActivationList,Comp.bind_val']
    linarith

 theorem ownerMarkers_registration_accounting (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (markers : List (Fin I.M)) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerFamilyStateInv D cert hmst I st) :
    ownerHistoryRegistrationWeight D cert hmst I weight (ownerMarkers_history D cert hmst I markers st) +
      ownerUnregisteredWeight D cert hmst I weight (ownerRunMarkers D cert hmst I markers st).val =
      ownerUnregisteredWeight D cert hmst I weight st := by
  induction markers generalizing st with
  | nil => simp only [ownerMarkers_history,ownerHistoryRegistrationWeight,ownerRunMarkers,Comp.pure_val,zero_add]
  | cons marker rest ih =>
    have hh := ownerActivationList_registration_accounting D cert hmst I weight (I.activations marker) st h
    have hr := ih (ownerRunActivationList D cert hmst I (I.activations marker) st).val
      (ownerRunActivationList_familyStateInv D cert hmst I _ st h)
    simp only [ownerMarkers_history,ownerHistoryRegistrationWeight_append,ownerRunMarkers,Comp.bind_val',Comp.emit_val]
    linarith

/-- Every atom's weight is charged at most once across the actual initialized
marker execution, for any nonnegative assignment of atom charges. -/
 theorem ownerDistances_registration_weight_le (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ownerHistoryRegistrationWeight D cert hmst I weight
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val) ≤
      ∑ a : Fin I.A, weight a := by
  have hh := ownerMarkers_registration_accounting D cert hmst I weight I.markerOrder
    (ownerInitialize D cert hmst I).val (ownerInitialize_familyStateInv D cert hmst I)
  have hafter : 0 ≤ ownerUnregisteredWeight D cert hmst I weight
      (ownerRunMarkers D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val).val :=
    Finset.sum_nonneg (fun a _ => hw a)
  have hbefore : ownerUnregisteredWeight D cert hmst I weight (ownerInitialize D cert hmst I).val ≤ ∑ a, weight a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hw a)
  linarith

 theorem ownerHistoryRegistrationWeight_one (I : OwnerSchedulerIndex D cert hmst)
    (events : List (OwnerSchedulerEvent D cert hmst I)) :
    ownerHistoryRegistrationWeight D cert hmst I (fun _ => 1) events =
      ((ownerHistoryRegistrations D cert hmst I events).length : ℝ) := by
  induction events with
  | nil => simp [ownerHistoryRegistrationWeight,ownerHistoryRegistrations]
  | cons e rest ih =>
    cases e <;> simp [ownerHistoryRegistrationWeight,ownerHistoryRegistrations,ih,Nat.cast_add,add_comm]

 theorem ownerDistances_registration_count_le (I : OwnerSchedulerIndex D cert hmst) :
    (ownerHistoryRegistrations D cert hmst I
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val)).length ≤ G.n := by
  have h := ownerDistances_registration_weight_le D cert hmst I (fun _ => 1) (fun _ => by norm_num)
  rw [ownerHistoryRegistrationWeight_one] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hh : (ownerHistoryRegistrations D cert hmst I
      (ownerMarkers_history D cert hmst I I.markerOrder (ownerInitialize D cert hmst I).val)).length ≤ I.A := by
    exact_mod_cast h
  exact hh.trans (ownerIndex_A_le D cert hmst I)

end SSSP.Auxiliary
