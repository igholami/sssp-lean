import SSSP.Auxiliary.OwnerFamilyStructural
import SSSP.Auxiliary.OwnerFamilyFuel
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- No recursive branch of the actual family cursor reaches zero fuel with a
nonempty todo list. The reverse accumulator does not affect cursor decisions. -/
noncomputable def OwnerFamilyCursorComplete (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) : ℕ → List (EvalPiece (I.familySize f)) →
      OwnerSchedulerState D cert hmst I → Prop
  | 0, todo, _ => todo = []
  | _+1, [], _ => True
  | fuel+1, .unreg lo hi :: rest, st =>
    if hlo : lo < I.familySize f then
      match st.familySFM f with
      | none => OwnerFamilyCursorComplete I f left right fuel rest st
      | some sfm =>
        let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
        match (checkDue left right ⊤ key.key).val with
        | none => OwnerFamilyCursorComplete I f left right fuel rest st
        | some z =>
          if lo ≤ key.idx.val ∧ key.idx.val ≤ hi then
            let res := (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st).val
            OwnerFamilyCursorComplete I f left right fuel (res.1 ++ rest) res.2
          else OwnerFamilyCursorComplete I f left right fuel rest st
    else OwnerFamilyCursorComplete I f left right fuel rest st
  | fuel+1, .reg pos :: rest, st =>
    OwnerFamilyCursorComplete I f left right fuel rest
      (ownerVisitAtomCell D cert hmst I (I.familyOrder f pos) left right st).val

set_option maxHeartbeats 0 in
theorem ownerScanFamily_fuel_complete (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (fuel : ℕ) (todo : List (EvalPiece (I.familySize f)))
    (st : OwnerSchedulerState D cert hmst I) (hfuel : familyCursorWork todo ≤ fuel) :
    OwnerFamilyCursorComplete D cert hmst I f left right fuel todo st := by
  induction fuel generalizing todo st with
  | zero =>
    have hz : familyCursorWork todo = 0 := by omega
    exact (familyCursorWork_eq_zero_iff todo).mp hz
  | succ fuel ih =>
    cases todo with
    | nil => trivial
    | cons piece rest =>
      have hp := familyPieceWork_pos piece
      rw [familyCursorWork_cons] at hfuel
      have hr : familyCursorWork rest ≤ fuel := by omega
      cases piece with
      | reg pos => exact ih rest _ hr
      | unreg lo hi =>
        by_cases hlo : lo < I.familySize f
        · cases hslot : st.familySFM f with
          | none => simpa only [OwnerFamilyCursorComplete,hlo,↓reduceDIte,hslot] using ih rest st hr
          | some sfm =>
            cases hdue : (checkDue left right ⊤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key).val with
            | none => simpa only [OwnerFamilyCursorComplete,hlo,↓reduceDIte,hslot,hdue] using ih rest st hr
            | some z =>
              by_cases hidx : lo ≤ (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ∧
                  (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx.val ≤ hi
              · let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
                let reg := (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st).val
                have hsplit := familySplitPieces_work lo hi key.idx hidx.1 hidx.2
                have hnew : familyCursorWork (reg.1 ++ rest) ≤ fuel := by
                  dsimp only [reg]
                  rw [ownerRegisterAtom_pieces,familyCursorWork_append]
                  omega
                have hh := ih (reg.1 ++ rest) reg.2 hnew
                simpa only [OwnerFamilyCursorComplete,hlo,↓reduceDIte,hslot,hdue,hidx,true_and,↓reduceIte] using hh
              · simpa only [OwnerFamilyCursorComplete,hlo,↓reduceDIte,hslot,hdue,hidx,true_and,↓reduceIte] using ih rest st hr
        · simpa only [OwnerFamilyCursorComplete,hlo,↓reduceDIte] using ih rest st hr

 theorem ownerFamily_activation_fuel_complete (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) (todo : List (EvalPiece (I.familySize f)))
    (st : OwnerSchedulerState D cert hmst I) (cuts : Finset ℕ)
    (hp : FamilyPiecesValid cuts todo) :
    OwnerFamilyCursorComplete D cert hmst I f left right (4 * I.familySize f + 2) todo st :=
  ownerScanFamily_fuel_complete D cert hmst I f left right _ todo st (by have := hp.cursorWork_le; omega)
end SSSP.Auxiliary
