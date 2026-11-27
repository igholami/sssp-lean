import SSSP.Auxiliary.OwnerLeaseRows
import SSSP.Auxiliary.OwnerFamilyTemporalFull
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerLeaseBirthWeight (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) : ℝ :=
  8 + 3 * (I.diameter a / I.width (I.familyOf a)) + ownerAtomBoundaryBudget D cert hmst I a

/-- An annotation of the genuine runtime output, together with the actual
query-and-visit work paid from its initial and newly born finite leases. -/
def OwnerLeaseCountResult (I : OwnerSchedulerIndex D cert hmst) (cell : OwnerFamilyActivation I.F)
    (out : List (EvalPiece (I.familySize cell.family)) × OwnerSchedulerState D cert hmst I)
    (history : List (OwnerSchedulerEvent D cert hmst I)) (initial : ℝ) : Prop :=
  ∃ row : List (EvalPiece (I.familySize cell.family) × ℝ),
    row.map Prod.fst = out.1 ∧ OwnerLeaseRowsValid D cert hmst I out.2 cell.family row ∧
    (ownerHistoryWork D cert hmst history : ℝ) + ownerLeaseRowPotential (I.width cell.family) cell.right row ≤
      initial + ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I) history

theorem ownerLeaseCountResult_lift (I : OwnerSchedulerIndex D cert hmst) (cell : OwnerFamilyActivation I.F)
    (out : List (EvalPiece (I.familySize cell.family)) × OwnerSchedulerState D cert hmst I)
    (eventsFront tail : List (OwnerSchedulerEvent D cert hmst I)) (initial next : ℝ)
    (hnext : OwnerLeaseCountResult D cert hmst I cell out tail next)
    (hstep : (ownerHistoryWork D cert hmst eventsFront : ℝ) + next ≤
      initial + ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I) eventsFront) :
    OwnerLeaseCountResult D cert hmst I cell out (eventsFront++tail) initial := by
  obtain ⟨row,hm,hv,hc⟩ := hnext
  refine ⟨row,hm,hv,?_⟩
  rw [ownerHistoryWork_append,ownerHistoryRegistrationWeight_append]
  push_cast
  linarith

theorem ownerLeaseRows_cons_of_map {n : ℕ} (row : List (EvalPiece n × ℝ))
    (piece : EvalPiece n) (rest : List (EvalPiece n)) (hm : row.map Prod.fst = piece::rest) :
    ∃ upper tail, row = (piece,upper)::tail ∧ tail.map Prod.fst = rest := by
  cases row with
  | nil => cases hm
  | cons entry tail =>
    rcases entry with ⟨p,upper⟩
    have he := List.cons.inj hm
    dsimp only at he
    obtain ⟨he,hrest⟩ := he
    subst p
    exact ⟨upper,tail,rfl,hrest⟩

 theorem ownerLeaseCountResult_done (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (fuel : ℕ)
    (doneRev : List (EvalPiece (I.familySize cell.family)))
    (row : List (EvalPiece (I.familySize cell.family) × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (hm : row.map Prod.fst = doneRev)
    (hv : OwnerLeaseRowsValid D cert hmst I st cell.family row) :
    OwnerLeaseCountResult D cert hmst I cell
      (ownerScanFamily D cert hmst I cell.family cell.left cell.right fuel doneRev [] st).val
      (ownerScanFamily_history D cert hmst I cell.family cell.left cell.right fuel [] st)
      (ownerLeaseRowPotential (I.width cell.family) cell.right row) := by
  refine ⟨row.reverse,?_,?_,?_⟩
  · cases fuel <;> simp only [ownerScanFamily,Comp.pure_val,List.append_nil,List.map_reverse,hm]
  · cases fuel <;> exact OwnerLeaseRowsValid.reverse D cert hmst I hv
  · cases fuel <;>
      simp only [ownerScanFamily_history,ownerHistoryWork,ownerHistoryRegistrationWeight,
        ownerLeaseRowPotential_reverse,Nat.cast_zero,zero_add,add_zero] <;> exact le_refl _

end SSSP.Auxiliary
