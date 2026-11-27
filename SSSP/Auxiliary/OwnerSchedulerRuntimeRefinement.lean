import SSSP.Auxiliary.OwnerSchedulerRuntime
import SSSP.Evaluation.RuntimeLoggedVisitNodeRefinement
import SSSP.Model.RefinementLaws

/-! The runtime scheduler has the same state transitions and emission logs as
the paper scheduler. One common factor bounds the entire composed trace. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerVisitAtomCellRuntime_refines (I : OwnerSchedulerIndex D cert hmst)
 (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
 Comp.Refines 8 (ownerVisitAtomCellRuntime D cert hmst I a lo hi st)
  (ownerVisitAtomCell D cert hmst I a lo hi st) := by
 rw [ownerVisitAtomCellRuntime,ownerVisitAtomCell]
 apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
 intro os
 cases os with
 | none =>exact Comp.Refines.refl (factor:=8) _ (by decide)
 | some localSt =>
   have hr :=((I.bundle a).onh.rootOrder_mem (I.localRoot a)).mp (I.localRoot_mem a)
   have hd :=(I.bundle a).onh.forest.depth_root (I.localRoot a) hr
   rw [hd,Nat.sub_zero]
   apply Comp.Refines.bind (visitNodeLoggedRuntime_refines (I.evalAux a) _ _ _ _ _ _ _)
   intro res
   exact Comp.Refines.refl (factor:=8) _ (by decide)

theorem ownerScanFamilyRuntime_refines (I : OwnerSchedulerIndex D cert hmst)
 (f : Fin I.F) (left right : ℝ) :
 ∀fuel doneRev todo (st : OwnerSchedulerState D cert hmst I),
 Comp.Refines 8 (ownerScanFamilyRuntime D cert hmst I f left right fuel doneRev todo st)
  (ownerScanFamily D cert hmst I f left right fuel doneRev todo st) := by
 intro fuel
 induction fuel with
 | zero =>intro doneRev todo st;exact Comp.Refines.refl (factor:=8) _ (by decide)
 | succ fuel ih =>
   intro doneRev todo st
   cases todo with
   | nil =>exact Comp.Refines.refl (factor:=8) _ (by decide)
   | cons piece rest =>
     cases piece with
     | unreg lo hi =>
       simp only [ownerScanFamilyRuntime,ownerScanFamily]
       split_ifs with hlo
       · cases hs : st.familySFM f with
         | none =>exact ih _ _ _
         | some sfm =>
           apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
           intro key
           apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
           intro due
           cases due with
           | none =>exact ih _ _ _
           | some z =>
             split_ifs
             · apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
               intro res
               exact ih _ _ _
             · exact ih _ _ _
       · exact ih _ _ _
     | reg pos =>
       simp only [ownerScanFamilyRuntime,ownerScanFamily]
       apply Comp.Refines.bind (ownerVisitAtomCellRuntime_refines D cert hmst I _ _ _ st)
       intro st1
       apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
       intro beforeDeadline
       split_ifs <;> first | exact ih _ _ _ | contradiction

theorem ownerRunActivationRuntime_refines (I : OwnerSchedulerIndex D cert hmst)
 (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I) :
 Comp.Refines 8 (ownerRunActivationRuntime D cert hmst I cell st)
  (ownerRunActivation D cert hmst I cell st) := by
 rw [ownerRunActivationRuntime,ownerRunActivation]
 apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
 intro pieces
 apply Comp.Refines.bind (ownerScanFamilyRuntime_refines D cert hmst I _ _ _ _ _ _ _)
 intro res
 exact Comp.Refines.refl (factor:=8) _ (by decide)

theorem ownerRunActivationListRuntime_refines (I : OwnerSchedulerIndex D cert hmst) :
 ∀cells (st : OwnerSchedulerState D cert hmst I),
 Comp.Refines 8 (ownerRunActivationListRuntime D cert hmst I cells st)
  (ownerRunActivationList D cert hmst I cells st) := by
 intro cells
 induction cells with
 | nil =>intro st;exact Comp.Refines.refl (factor:=8) _ (by decide)
 | cons cell rest ih =>
   intro st
   rw [ownerRunActivationListRuntime,ownerRunActivationList]
   apply Comp.Refines.bind (ownerRunActivationRuntime_refines D cert hmst I cell st)
   exact ih

theorem ownerRunMarkersRuntime_refines (I : OwnerSchedulerIndex D cert hmst) :
 ∀markers (st : OwnerSchedulerState D cert hmst I),
 Comp.Refines 8 (ownerRunMarkersRuntime D cert hmst I markers st)
  (ownerRunMarkers D cert hmst I markers st) := by
 intro markers
 induction markers with
 | nil =>intro st;exact Comp.Refines.refl (factor:=8) _ (by decide)
 | cons marker rest ih =>
   intro st
   rw [ownerRunMarkersRuntime,ownerRunMarkers]
   apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
   intro cells
   apply Comp.Refines.bind (ownerRunActivationListRuntime_refines D cert hmst I cells st)
   exact ih

theorem ownerDistancesWithIndexRuntime_refines (I : OwnerSchedulerIndex D cert hmst) :
 Comp.Refines 8 (ownerDistancesWithIndexRuntime D cert hmst I)
  (ownerDistancesWithIndex D cert hmst I) := by
 rw [ownerDistancesWithIndexRuntime,ownerDistancesWithIndex]
 apply Comp.Refines.bind (Comp.Refines.refl (factor:=8) _ (by decide))
 intro st0
 apply Comp.Refines.bind (ownerRunMarkersRuntime_refines D cert hmst I _ st0)
 intro stF
 exact Comp.Refines.refl (factor:=8) _ (by decide)
end SSSP.Auxiliary
