import SSSP.Auxiliary.OwnerFamilySchedule
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Proof-only observations of the executed controller branches. The observer
advances states using the actual computations; it does not supply labels,
operations, scheduling decisions, or a replacement execution. -/
inductive OwnerSchedulerEvent (I : OwnerSchedulerIndex D cert hmst)
  | query (f : Fin I.F) (lo hi : ℕ) (left right : ℝ) (key : WithTop ℝ)
  | registration (f : Fin I.F) (lo hi : ℕ) (pos : Fin (I.familySize f)) (z right : ℝ)
  | visit (a : Fin I.A) (left right : ℝ)

noncomputable def ownerScanFamily_history (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) : ℕ → List (EvalPiece (I.familySize f)) →
      OwnerSchedulerState D cert hmst I → List (OwnerSchedulerEvent D cert hmst I)
  | 0, _, _ => []
  | _+1, [], _ => []
  | fuel+1, .unreg lo hi :: rest, st =>
    if hlo : lo < I.familySize f then
      match st.familySFM f with
      | none => ownerScanFamily_history I f left right fuel rest st
      | some sfm =>
        let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
        .query f lo hi left right key.key ::
        match (checkDue left right ⊤ key.key).val with
        | none => ownerScanFamily_history I f left right fuel rest st
        | some z =>
          if lo ≤ key.idx.val ∧ key.idx.val ≤ hi then
            let reg := (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st).val
            .registration f lo hi key.idx z right :: ownerScanFamily_history I f left right fuel (reg.1 ++ rest) reg.2
          else ownerScanFamily_history I f left right fuel rest st
    else ownerScanFamily_history I f left right fuel rest st
  | fuel+1, .reg pos :: rest, st =>
    .visit (I.familyOrder f pos) left right :: ownerScanFamily_history I f left right fuel rest
      (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val

noncomputable def ownerActivation_history (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I) :=
  ownerScanFamily_history D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) (st.pieces cell.family) st

noncomputable def ownerActivationList_history (I : OwnerSchedulerIndex D cert hmst) :
    List (OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I → List (OwnerSchedulerEvent D cert hmst I)
  | [], _ => []
  | cell :: rest, st => ownerActivation_history D cert hmst I cell st ++
      ownerActivationList_history I rest (ownerRunActivation D cert hmst I cell st).val

noncomputable def ownerMarkers_history (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M) → OwnerSchedulerState D cert hmst I → List (OwnerSchedulerEvent D cert hmst I)
  | [], _ => []
  | marker :: rest, st => ownerActivationList_history D cert hmst I (I.activations marker) st ++
      ownerMarkers_history I rest (ownerRunActivationList D cert hmst I (I.activations marker) st).val

noncomputable def ownerHistoryRegistrations (I : OwnerSchedulerIndex D cert hmst)
    (events : List (OwnerSchedulerEvent D cert hmst I)) : List (Fin I.A) :=
  events.filterMap fun e => match e with
    | .registration f _ _ p _ _ => some (I.familyOrder f p)
    | _ => none

noncomputable def ownerUnregisteredCount (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : ℕ :=
  (Finset.univ.filter fun a : Fin I.A => st.registered a = false).card

 theorem ownerRegistration_count_drop (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hfalse : st.registered (I.familyOrder f pos) = false) :
    ownerUnregisteredCount D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 + 1 =
      ownerUnregisteredCount D cert hmst I st := by
  unfold ownerUnregisteredCount
  rw [ownerRegisterAtom_registered]
  let a := I.familyOrder f pos
  let old := Finset.univ.filter fun a : Fin I.A => st.registered a = false
  have hm : a ∈ old := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfalse⟩
  have he : (Finset.univ.filter fun b : Fin I.A => Function.update st.registered a true b = false) = old.erase a := by
    ext b
    by_cases hb : b = a
    · subst b; simp
    · simp [Function.update_of_ne hb,Finset.mem_erase,hb,old]
  rw [he]
  exact Finset.card_erase_add_one hm
noncomputable def ownerHistoryRegistrationWeight (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) : List (OwnerSchedulerEvent D cert hmst I) → ℝ
  | [] => 0
  | .registration f _ _ pos _ _ :: rest => weight (I.familyOrder f pos) + ownerHistoryRegistrationWeight I weight rest
  | _ :: rest => ownerHistoryRegistrationWeight I weight rest

noncomputable def ownerUnregisteredWeight (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I) : ℝ :=
  ∑ a ∈ (Finset.univ.filter fun a : Fin I.A => st.registered a = false), weight a

 theorem ownerHistoryRegistrationWeight_append (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (xs ys : List (OwnerSchedulerEvent D cert hmst I)) :
    ownerHistoryRegistrationWeight D cert hmst I weight (xs ++ ys) =
      ownerHistoryRegistrationWeight D cert hmst I weight xs + ownerHistoryRegistrationWeight D cert hmst I weight ys := by
  induction xs with
  | nil => simp [ownerHistoryRegistrationWeight]
  | cons x rest ih => cases x <;> simp [ownerHistoryRegistrationWeight,ih,add_assoc]

 theorem ownerUnregisteredWeight_congr (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (st st' : OwnerSchedulerState D cert hmst I)
    (he : st'.registered = st.registered) :
    ownerUnregisteredWeight D cert hmst I weight st' = ownerUnregisteredWeight D cert hmst I weight st := by
  unfold ownerUnregisteredWeight
  rw [he]

 theorem ownerRegistration_weight_drop (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin I.A → ℝ) (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hfalse : st.registered (I.familyOrder f pos) = false) :
    ownerUnregisteredWeight D cert hmst I weight (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 +
      weight (I.familyOrder f pos) = ownerUnregisteredWeight D cert hmst I weight st := by
  unfold ownerUnregisteredWeight
  rw [ownerRegisterAtom_registered]
  let a := I.familyOrder f pos
  let old := Finset.univ.filter fun a : Fin I.A => st.registered a = false
  have hm : a ∈ old := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfalse⟩
  have he : (Finset.univ.filter fun b : Fin I.A => Function.update st.registered a true b = false) = old.erase a := by
    ext b
    by_cases hb : b = a
    · subst b; simp
    · simp [Function.update_of_ne hb,Finset.mem_erase,hb,old]
  rw [he]
  exact Finset.sum_erase_add old weight hm

end SSSP.Auxiliary
