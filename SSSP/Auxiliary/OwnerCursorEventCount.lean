import SSSP.Auxiliary.OwnerSchedulerHistory
import SSSP.Auxiliary.OwnerLeaseRows
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- A genuine registration creates at most three cursor pieces. -/
theorem familySplitPieces_length_le_three {n : ℕ} (lo hi : ℕ) (pos : Fin n) :
    (familySplitPieces lo hi pos).length ≤ 3 := by
  unfold familySplitPieces
  split_ifs <;> simp

/-- Every actual query and visit consumes a cursor piece. A registration
creates at most three new pieces and one registration event. This bound
also applies to truncated prefixes and uses no temporal or cost premise. -/
theorem ownerScanFamily_event_count (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (todo : List (EvalPiece (I.familySize f))) (st : OwnerSchedulerState D cert hmst I) :
    (ownerScanFamily_history D cert hmst I f left right fuel todo st).length ≤
      todo.length + 4 * (ownerHistoryRegistrations D cert hmst I
        (ownerScanFamily_history D cert hmst I f left right fuel todo st)).length := by
  induction fuel generalizing todo st with
  | zero => simp [ownerScanFamily_history,ownerHistoryRegistrations]
  | succ fuel ih =>
    cases todo with
    | nil => simp [ownerScanFamily_history,ownerHistoryRegistrations]
    | cons piece rest =>
      cases piece with
      | unreg lo hi =>
        simp only [ownerScanFamily_history]
        split_ifs with hlo
        · cases hsf : st.familySFM f with
          | none =>
            have hh := ih rest st
            simp only [List.length_cons]
            omega
          | some sfm =>
            simp only
            split
            · have hh := ih rest st
              simp only [List.length_cons,ownerHistoryRegistrations,List.filterMap_cons,List.filterMap_nil]
              try dsimp only
              unfold ownerHistoryRegistrations at hh
              omega
            · rename_i z hcheck
              split_ifs
              · let reg := (ownerRegisterAtom D cert hmst I f right z lo hi (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx st).val
                have hh := ih (reg.1 ++ rest) reg.2
                have hl : reg.1.length ≤ 3 := by
                  dsimp only [reg]
                  rw [ownerRegisterAtom_pieces]
                  exact familySplitPieces_length_le_three _ _ _
                simp only [List.length_append] at hh
                simp only [List.length_cons,ownerHistoryRegistrations,List.filterMap_cons,List.filterMap_nil]
                try dsimp only
                unfold ownerHistoryRegistrations at hh
                dsimp only [reg] at hh hl
                omega
              · have hh := ih rest st
                simp only [List.length_cons,ownerHistoryRegistrations,List.filterMap_cons,List.filterMap_nil]
                try dsimp only
                unfold ownerHistoryRegistrations at hh
                omega
        · have hh := ih rest st
          simp only [List.length_cons]
          omega
      | reg pos =>
        have hh := ih rest (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val
        simp only [ownerScanFamily_history,List.length_cons,ownerHistoryRegistrations,List.filterMap_cons,List.filterMap_nil]
        try dsimp only
        unfold ownerHistoryRegistrations at hh
        omega

/-- Every actual controller event is either a query/visit or a registration. -/
theorem ownerHistory_length (I : OwnerSchedulerIndex D cert hmst)
    (events : List (OwnerSchedulerEvent D cert hmst I)) :
    events.length = ownerHistoryWork D cert hmst events + (ownerHistoryRegistrations D cert hmst I events).length := by
  induction events with
  | nil => simp [ownerHistoryWork,ownerHistoryRegistrations]
  | cons e rest ih =>
    cases e <;> simp only [List.length_cons,ownerHistoryWork,ownerHistoryRegistrations,List.filterMap_cons] <;>
      (try simp only [List.length_cons] at *) <;> unfold ownerHistoryRegistrations at ih <;> omega

end SSSP.Auxiliary
