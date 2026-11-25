import SSSP.Auxiliary.OwnerFamilyStructural
import SSSP.Auxiliary.OwnerPendingInvariant
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The active family's cursor owns its current partition; persistent `pieces`
is written only after the cursor returns. Other family cut sets are unchanged. -/
def OwnerFamilyScanPost (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (cuts : ∀ g : Fin I.F, Finset ℕ)
    (out : List (EvalPiece (I.familySize f)) × OwnerSchedulerState D cert hmst I) : Prop :=
  ∃ newcuts, OwnerFamilySFMInv D cert hmst I out.2 newcuts ∧
    FamilyPiecesValid (newcuts f) out.1 ∧
    OwnerFamilyRegistration D cert hmst I out.2 f out.1 ∧
    OwnerUnregisteredUnopened D cert hmst I out.2 ∧
    ∀ g, g ≠ f → newcuts g = cuts g

set_option maxHeartbeats 0 in
theorem ownerScanFamily_structural (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ)
    (doneRev todo : List (EvalPiece (I.familySize f)))
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ g : Fin I.F, Finset ℕ)
    (hs : OwnerFamilySFMInv D cert hmst I st cuts)
    (hp : FamilyPiecesValid (cuts f) (doneRev.reverse ++ todo))
    (hb : OwnerFamilyRegistration D cert hmst I st f (doneRev.reverse ++ todo))
    (hu : OwnerUnregisteredUnopened D cert hmst I st) :
    OwnerFamilyScanPost D cert hmst I f cuts
      (ownerScanFamily D cert hmst I f left right fuel doneRev todo st).val := by
  induction fuel generalizing doneRev todo st cuts with
  | zero => exact ⟨cuts,hs,hp,hb,hu,fun _ _ => rfl⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      change OwnerFamilyScanPost D cert hmst I f cuts (doneRev.reverse,st)
      refine ⟨cuts,hs,?_,?_,hu,fun _ _ => rfl⟩
      · simpa only [List.append_nil] using hp
      · simpa only [List.append_nil] using hb
    | cons piece rest =>
      have hskip := ih (piece :: doneRev) rest st cuts hs
        (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
        (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb) hu
      cases piece with
      | unreg lo hi =>
        by_cases hlo : lo < I.familySize f
        · cases hslot : st.familySFM f with
          | none => simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot] using hskip
          | some sfm =>
            let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
            cases hdue : (checkDue left right ⊤ key.key).val with
            | none =>
              dsimp only [key] at hdue
              simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue] using hskip
            | some z =>
              dsimp only [key] at hdue
              by_cases hidx : lo ≤ key.idx.val ∧ key.idx.val ≤ hi
              · dsimp only [key] at hidx
                let reg := (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st).val
                let cuts1 := Function.update cuts f (familySplitCuts (cuts f) lo hi key.idx.val)
                have hrun := hp.wf (.unreg lo hi) (List.mem_append_right _ (List.mem_cons_self ..))
                have hs1 : OwnerFamilySFMInv D cert hmst I reg.2 cuts1 :=
                  ownerRegisterAtom_familySFMInv D cert hmst I f right z lo hi key.idx st cuts hs sfm hslot hrun hidx.1 hidx.2
                have hp1 : FamilyPiecesValid (cuts1 f) (doneRev.reverse ++ reg.1 ++ rest) := by
                  rw [ownerRegisterAtom_pieces]
                  simpa only [cuts1,Function.update_self] using hp.split_run key.idx hidx.1 hidx.2
                have hb1 : OwnerFamilyRegistration D cert hmst I reg.2 f (doneRev.reverse ++ reg.1 ++ rest) := by
                  rw [ownerRegisterAtom_pieces]
                  exact OwnerFamilyRegistration.of_registered_eq D cert hmst
                    (ownerFamilyRegistration_split_run D cert hmst I st f (cuts f) doneRev.reverse rest lo hi key.idx hidx.1 hidx.2 hp hb)
                    (ownerRegisterAtom_registered D cert hmst I f right z lo hi key.idx st)
                have hu1 : OwnerUnregisteredUnopened D cert hmst I reg.2 :=
                  ownerRegisterAtom_unregisteredUnopened D cert hmst I f right z lo hi key.idx st hu
                obtain ⟨cuts2,hs2,hp2,hb2,hu2,hother⟩ := ih doneRev (reg.1 ++ rest) reg.2 cuts1 hs1
                  (by simpa only [List.append_assoc] using hp1)
                  (by simpa only [List.append_assoc] using hb1) hu1
                have hout : OwnerFamilyScanPost D cert hmst I f cuts
                    (ownerScanFamily D cert hmst I f left right fuel doneRev (reg.1 ++ rest) reg.2).val := by
                  refine ⟨cuts2,hs2,hp2,hb2,hu2,?_⟩
                  intro g hg
                  exact (hother g hg).trans (Function.update_of_ne hg _ _)
                simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,true_and,↓reduceIte] using hout
              · dsimp only [key] at hidx
                simpa only [ownerScanFamily,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,true_and,↓reduceIte] using hskip
        · simpa only [ownerScanFamily,hlo,↓reduceDIte] using hskip
      | reg pos =>
        let st1 := (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val
        have hs1 : OwnerFamilySFMInv D cert hmst I st1 cuts :=
          ownerVisitAtomCell_familySFMInv D cert hmst I _ _ _ st cuts hs
        have hb1 : OwnerFamilyRegistration D cert hmst I st1 f (doneRev.reverse ++ .reg pos :: rest) :=
          OwnerFamilyRegistration.of_registered_eq D cert hmst hb
            (ownerVisitAtomCell_registered D cert hmst I _ _ _ st)
        have hreg : st.registered (I.familyOrder f pos) = true :=
          hb (.reg pos) (List.mem_append_right _ (List.mem_cons_self ..))
        have hu1 : OwnerUnregisteredUnopened D cert hmst I st1 :=
          ownerVisitAtomCell_unregisteredUnopened D cert hmst I _ _ _ st hu hreg
        have hkeep := ih (.reg pos :: doneRev) rest st1 cuts hs1
          (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
          (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb1) hu1
        have hdropList : (doneRev.reverse ++ rest).Sublist (doneRev.reverse ++ .reg pos :: rest) :=
          (List.Sublist.cons (.reg pos) (List.Sublist.refl rest)).append_left _
        have hdrop := ih doneRev rest st1 cuts hs1 (hp.sublist hdropList)
          (OwnerFamilyRegistration.sublist D cert hmst hb1 hdropList) hu1
        simp only [ownerScanFamily,Comp.bind_val']
        split_ifs
        · exact hdrop
        · exact hkeep
end SSSP.Auxiliary
