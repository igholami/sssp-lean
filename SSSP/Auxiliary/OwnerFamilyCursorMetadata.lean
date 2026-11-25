import SSSP.Auxiliary.OwnerFamilyStructural
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

set_option maxHeartbeats 0 in
theorem ownerScanFamily_projection {α : Type*} (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (field : OwnerSchedulerState D cert hmst I → α)
    (hvisit : ∀ pos s, field (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right s).val = field s)
    (hregister : ∀ z lo hi pos s, field (ownerRegisterAtom D cert hmst I f right z lo hi pos s).val.2 = field s)
    (fuel : ℕ) (doneRev todo : List (EvalPiece (I.familySize f))) (st : OwnerSchedulerState D cert hmst I) :
    field (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2 = field st := by
  induction fuel generalizing doneRev todo st with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons piece rest =>
      have hskip := ih (piece :: doneRev) rest st
      cases piece with
      | unreg lo hi =>
        by_cases hlo : lo < I.familySize f
        · cases hslot : st.familySFM f with
          | none => simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot] using hskip
          | some sfm =>
            cases hdue : (checkDue left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val with
            | none => simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue] using hskip
            | some z =>
              by_cases hidx : lo ≤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ∧
                  (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ≤ hi
              · let reg := (ownerRegisterAtom D cert hmst I f right z lo hi (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx st).val
                have hh := (ih doneRev (reg.1 ++ rest) reg.2).trans (hregister z lo hi _ st)
                simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,true_and,↓reduceIte] using hh
              · simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,true_and,↓reduceIte] using hskip
        · simpa only [ownerScanFamily,hlo,↓reduceDIte] using hskip
      | reg pos =>
        let st1 := (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val
        have hdrop := (ih doneRev rest st1).trans (hvisit pos st)
        have hkeep := (ih (.reg pos :: doneRev) rest st1).trans (hvisit pos st)
        simp only [ownerScanFamily,Comp.bind_val']
        split_ifs
        · exact hdrop
        · exact hkeep

 theorem ownerScanFamily_statePieces (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f))) (st : OwnerSchedulerState D cert hmst I) :
    (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2.pieces = st.pieces :=
  ownerScanFamily_projection D cert hmst I f left right (fun s => s.pieces)
    (fun pos s => ownerVisitAtomCell_pieces D cert hmst I _ _ _ s)
    (fun z lo hi pos s => ownerRegisterAtom_statePieces D cert hmst I f right z lo hi pos s)
    fuel doneRev todo st

 theorem ownerScanFamily_registered_outside (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f))) (st : OwnerSchedulerState D cert hmst I)
    (a : Fin I.A) (ha : I.familyOf a ≠ f) :
    (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val.2.registered a = st.registered a := by
  apply ownerScanFamily_projection D cert hmst I f left right (fun s => s.registered a)
  · intro pos s
    exact congrFun (ownerVisitAtomCell_registered D cert hmst I _ _ _ s) a
  · intro z lo hi pos s
    rw [ownerRegisterAtom_registered]
    have hne : a ≠ I.familyOrder f pos := by
      intro he
      apply ha
      rw [he,I.familyOf_order]
    exact Function.update_of_ne hne _ _
end SSSP.Auxiliary
