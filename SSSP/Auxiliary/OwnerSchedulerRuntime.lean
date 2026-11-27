import SSSP.Auxiliary.OwnerSchedulerCore
import SSSP.Evaluation.RuntimeLoggedVisitNode

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-! Successive-step owner scheduler. Returned local states and emission logs
flow directly into posting and subsequent family activations. -/
noncomputable def ownerVisitAtomCellRuntime (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.emit .arrayRead (st.localState a)) fun os =>
  match os with
  | none => Comp.pure st
  | some localSt =>
    Comp.bind (visitNodeLoggedRuntime (I.evalAux a)
      (I.bundle a).onh.K
      (I.localRoot a) lo hi (st.deadline a) none (localSt, [])) fun res =>
    Comp.bind (Comp.emit .arrayWrite {st with localState := Function.update st.localState a (some res.1)}) fun st' =>
      ownerProcessEmissionLog D cert hmst I a res.2 st'

noncomputable def ownerScanFamilyRuntime (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) :
    ℕ → List (EvalPiece (I.familySize f)) → List (EvalPiece (I.familySize f)) →
      OwnerSchedulerState D cert hmst I →
      Comp (List (EvalPiece (I.familySize f)) × OwnerSchedulerState D cert hmst I)
  | 0, doneRev, todo, st => Comp.pure (doneRev.reverse ++ todo, st)
  | _ + 1, doneRev, [], st => Comp.pure (doneRev.reverse, st)
  | fuel + 1, doneRev, .unreg lo hi :: rest, st =>
    if hlo : lo < I.familySize f then
      match st.familySFM f with
      | none => ownerScanFamilyRuntime I f left right fuel (.unreg lo hi :: doneRev) rest st
      | some sfm =>
        Comp.bind (splitFindminSFM.findMin sfm ⟨lo, hlo⟩) fun key =>
        Comp.bind (checkDue left right ⊤ key.key) fun due =>
        match due with
        | none => ownerScanFamilyRuntime I f left right fuel (.unreg lo hi :: doneRev) rest st
        | some z =>
          if lo ≤ key.idx.val ∧ key.idx.val ≤ hi then
            Comp.bind (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st) fun res =>
              ownerScanFamilyRuntime I f left right fuel doneRev (res.1 ++ rest) res.2
          else ownerScanFamilyRuntime I f left right fuel (.unreg lo hi :: doneRev) rest st
    else ownerScanFamilyRuntime I f left right fuel (.unreg lo hi :: doneRev) rest st
  | fuel + 1, doneRev, .reg pos :: rest, st =>
    let a := I.familyOrder f pos
    Comp.bind (ownerVisitAtomCellRuntime D cert hmst I a left right st) fun st1 =>
    Comp.bind (KeyEntry.compWithTopLe (right : WithTop ℝ) (st1.deadline a)) fun beforeDeadline =>
    let retired := match st1.localState a with
      | none => false
      | some localSt => match localSt.status (I.localRoot a) with | .retired => true | _ => false
    if retired || !beforeDeadline then ownerScanFamilyRuntime I f left right fuel doneRev rest st1
    else ownerScanFamilyRuntime I f left right fuel (.reg pos :: doneRev) rest st1

noncomputable def ownerRunActivationRuntime (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.emit .arrayRead (st.pieces cell.family)) fun pieces =>
  Comp.bind (ownerScanFamilyRuntime D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] pieces st) fun res =>
    Comp.emit .arrayWrite {res.2 with pieces := Function.update res.2.pieces cell.family res.1}

noncomputable def ownerRunActivationListRuntime (I : OwnerSchedulerIndex D cert hmst) :
    List (OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | cell :: rest, st =>
    Comp.bind (ownerRunActivationRuntime D cert hmst I cell st) fun st' => ownerRunActivationListRuntime I rest st'

/-- Only the current marker's activation list is traversed. -/
noncomputable def ownerRunMarkersRuntime (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M) → OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | marker :: rest, st =>
    Comp.bind (Comp.emit .arrayRead (I.activations marker)) fun cells =>
    Comp.bind (ownerRunActivationListRuntime D cert hmst I cells st) fun st' => ownerRunMarkersRuntime I rest st'

noncomputable def ownerDistancesWithIndexRuntime (I : OwnerSchedulerIndex D cert hmst) :
    Comp (Fin (auxGraph D cert).n → WithTop ℝ) :=
  Comp.bind (ownerInitialize D cert hmst I) fun st0 =>
  Comp.bind (ownerRunMarkersRuntime D cert hmst I I.markerOrder st0) fun stF =>
  Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => (⊤ : WithTop ℝ))) fun arr0 =>
  Comp.bind (ownerExtractAtoms D cert hmst I stF (List.finRange I.A) arr0) fun arr =>
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
    Comp.emit .arrayWrite (Function.update arr (auxRoot D cert) (zero : WithTop ℝ))

end SSSP.Auxiliary
