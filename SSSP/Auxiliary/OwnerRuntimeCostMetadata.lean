import SSSP.Auxiliary.OwnerRuntimeMetadata
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerScanFamily_reg_cost_eq (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev rest : List (EvalPiece (I.familySize f))) (pos : Fin (I.familySize f))
    (st after : OwnerSchedulerState D cert hmst I)
    (hafter : (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val = after)
    (s : OwnerLocalState D cert hmst I (I.familyOrder f pos))
    (hs : after.localState (I.familyOrder f pos) = some s) :
    (ownerScanFamily D cert hmst I f left right (fuel+1) doneRev (.reg pos :: rest) st).cost =
      (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).cost + 2 +
      if s.status (I.localRoot (I.familyOrder f pos)) = .retired ∨
          ¬ (right : WithTop ℝ) ≤ after.deadline (I.familyOrder f pos) then
        (ownerScanFamily D cert hmst I f left right fuel doneRev rest after).cost
      else (ownerScanFamily D cert hmst I f left right fuel (.reg pos :: doneRev) rest after).cost := by
  classical
  simp only [ownerScanFamily,Comp.bind_cost',Comp.bind_val',hafter,KeyEntry.compWithTopLe_cost,
    KeyEntry.compWithTopLe_val,hs]
  by_cases hcap : (right : WithTop ℝ) ≤ after.deadline (I.familyOrder f pos)
  · have hb := (KeyEntry.compWithTopLe_val (right : WithTop ℝ) (after.deadline (I.familyOrder f pos))).mpr hcap
    cases hstatus : s.status (I.localRoot (I.familyOrder f pos)) <;>
      simp [hstatus,hcap,hb,Nat.add_assoc]
  · have hb : (KeyEntry.compWithTopLe (right : WithTop ℝ) (after.deadline (I.familyOrder f pos))).val = false := by
      cases he : (KeyEntry.compWithTopLe (right : WithTop ℝ) (after.deadline (I.familyOrder f pos))).val with
      | false => rfl
      | true => exact False.elim (hcap ((KeyEntry.compWithTopLe_val _ _).mp he))
    cases hstatus : s.status (I.localRoot (I.familyOrder f pos)) <;>
      simp [hstatus,hcap,hb,Nat.add_assoc]
end SSSP.Auxiliary
