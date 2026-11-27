import SSSP.Auxiliary.OwnerPostingLocality
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerPostOfferList_deadline (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerPostOfferList D cert hmst I offers st).val.deadline = st.deadline := by
  induction offers generalizing st with
  | nil => rfl
  | cons offer rest ih => exact (ih _).trans (ownerPostPending_deadline D cert hmst I _ _ st)

theorem ownerProcessEmissionLog_deadline (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I) :
    (ownerProcessEmissionLog D cert hmst I a events st).val.deadline = st.deadline := by
  induction events generalizing st with
  | nil => rfl
  | cons event rest ih => exact (ih _).trans (ownerPostOfferList_deadline D cert hmst I _ st)

theorem ownerVisitAtomCell_deadline (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    (ownerVisitAtomCell D cert hmst I a lo hi st).val.deadline = st.deadline := by
  unfold ownerVisitAtomCell
  simp only [Comp.bind_val',Comp.emit_val]
  cases hs : st.localState a with
  | none => rfl
  | some s =>
    simp only [Comp.bind_val',Comp.emit_val,ownerProcessEmissionLog_deadline]
/-- Normalize the actual registered-piece drop test to its semantic condition,
retaining the returned local status and inclusive deadline comparison. -/
theorem ownerScanFamily_reg_val (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev rest : List (EvalPiece (I.familySize f))) (pos : Fin (I.familySize f))
    (st after : OwnerSchedulerState D cert hmst I)
    (hafter : (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val = after)
    (s : OwnerLocalState D cert hmst I (I.familyOrder f pos))
    (hs : after.localState (I.familyOrder f pos) = some s) :
    (ownerScanFamily D cert hmst I f left right (fuel+1) doneRev (.reg pos :: rest) st).val =
      if s.status (I.localRoot (I.familyOrder f pos)) = .retired ∨
          ¬ (right : WithTop ℝ) ≤ after.deadline (I.familyOrder f pos) then
        (ownerScanFamily D cert hmst I f left right fuel doneRev rest after).val
      else (ownerScanFamily D cert hmst I f left right fuel (.reg pos :: doneRev) rest after).val := by
  classical
  simp only [ownerScanFamily,Comp.bind_val',hafter,KeyEntry.compWithTopLe,Comp.emit_val,hs]
  cases hstatus : s.status (I.localRoot (I.familyOrder f pos)) <;>
    by_cases hcap : (right : WithTop ℝ) ≤ after.deadline (I.familyOrder f pos) <;>
      simp [hstatus,hcap]

end SSSP.Auxiliary
