import SSSP.Auxiliary.OwnerDistances
import SSSP.Auxiliary.OwnerExitCorrectness
import SSSP.Evaluation.LoggedCost
import SSSP.Evaluation.LoggedCoverage

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

structure OwnerFamilyActivation (F : ℕ) where
  family : Fin F
  left : ℝ
  right : ℝ

/-- Static preprocessed lookup tables and local representations. No distance
solution or dynamically chosen event sequence is supplied by this index. -/
structure OwnerSchedulerIndex where
  A : ℕ
  F : ℕ
  M : ℕ
  rep : Fin A → Fin (auxGraph D cert).n
  rep_nonroot : ∀ a, rep a ≠ auxRoot D cert
  rep_canonical : ∀ a, atomRep D cert (rep a) = rep a
  bundle : ∀ a, AtomLocalBundle D cert hmst (rep a) (rep_nonroot a)
  localN_pos : ∀ a, 1 ≤ (bundle a).cap.D.N
  evalAux : ∀ a, EvalAux (bundle a).onh
  localRoot : ∀ a, Fin (bundle a).onh.K
  localRoot_mem : ∀ a, localRoot a ∈ (bundle a).onh.rootOrder
  localRoot_all : ∀ a x, (bundle a).onh.forest.IsAncestor (localRoot a) ((bundle a).onh.leaf x)
  atomOfVertex : ∀ v : Fin (auxGraph D cert).n, v ≠ auxRoot D cert → Fin A
  rep_atom : ∀ a, atomOfVertex (rep a) (rep_nonroot a) = a
  atomOfVertex_spec : ∀ v hv, rep (atomOfVertex v hv) = atomRep D cert v
  native : ∀ v (hv : v ≠ auxRoot D cert), Fin (bundle (atomOfVertex v hv)).cap.D.N
  native_eq : ∀ v hv, native v hv =
    (bundle (atomOfVertex v hv)).cap.nativeEntry
      (atomVertIdx D cert (rep (atomOfVertex v hv)) v (by
        rw [atomOfVertex_spec v hv]
        exact mem_atomOf_atomRep D cert v))
  native_proj : ∀ v hv, (bundle (atomOfVertex v hv)).cap.D.proj (native v hv) = v
  familyID : Fin F → Fin (auxGraph D cert).n × ℕ
  familyID_mem : ∀ f, familyID f ∈ occupiedFamilies D cert
  familyID_inj : Function.Injective familyID
  familyOf : Fin A → Fin F
  familySize : Fin F → ℕ
  familySize_pos : ∀ f, 1 ≤ familySize f
  familyOrder : ∀ f, Fin (familySize f) → Fin A
  familyPos : ∀ a, Fin (familySize (familyOf a))
  familyPos_spec : ∀ a, familyOrder (familyOf a) (familyPos a) = a
  familyOf_order : ∀ f i, familyOf (familyOrder f i) = f
  familyOrder_inj : ∀ f, Function.Injective (familyOrder f)
  familyOrder_reps : ∀ f, (List.finRange (familySize f)).map (fun i => rep (familyOrder f i)) =
    familyOrderedAtoms D cert (familyID f).1 (familyID f).2
  diameter : Fin A → ℝ
  diameter_nonneg : ∀ a, 0 ≤ diameter a
  diameter_eq : ∀ a, diameter a = atomTreeWeight D cert (rep a)
  gap : Fin F → ℕ → ℝ
  gap_nonneg : ∀ f i, 0 ≤ gap f i
  gap_eq : ∀ f i, gap f i = familyGap D cert (familyID f).1 (familyID f).2 i
  width : Fin F → ℝ
  width_pos : ∀ f, 0 < width f
  width_eq : ∀ f, width f = familyQ D cert (familyID f).1 (familyID f).2
  localUnits_le : ∀ a C, (bundle a).onh.isInternal C = true →
    (bundle a).onh.nu C ≤ width (familyOf a)
  exitIndex : OwnerExitIndex D cert
  markerOf : Fin M ≃ Fin (markerDAG D cert).k
  markerOrder : List (Fin M)
  markerOrder_perm : markerOrder.Perm (List.finRange M)
  markerOrder_topo : ∀ a c, markerOf c ∈ (markerDAG D cert).adj (markerOf a) →
    markerOrder.idxOf a < markerOrder.idxOf c
  activations : Fin M → List (OwnerFamilyActivation F)
  activation_width : ∀ m c, c ∈ activations m → c.right = c.left + width c.family

abbrev OwnerLocalState (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :=
  EvalState (I.bundle a).onh (I.localN_pos a)

/-- Persistent mutable scheduler state: local evaluators, independent family
split-findmin instances, registration pieces and inclusive atom deadlines. -/
structure OwnerSchedulerState (I : OwnerSchedulerIndex D cert hmst) where
  localState : ∀ a, Option (OwnerLocalState D cert hmst I a)
  familySFM : ∀ f, Option (splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
  familyKeys : ∀ f, Fin (I.familySize f) → WithTop ℝ
  pieces : ∀ f, List (EvalPiece (I.familySize f))
  registered : Fin I.A → Bool
  deadline : Fin I.A → WithTop ℝ

/-- Post a concrete outside offer to its native local state. Before registration,
also decrease the corresponding family-level atom-minimum key. -/
noncomputable def ownerPostPending (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  if hv : v ≠ auxRoot D cert then
    let a := I.atomOfVertex v hv
    Comp.bind (Comp.emit .arrayRead (st.localState a)) fun os =>
    match os with
    | none => Comp.pure st
    | some localSt =>
      Comp.bind (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt) fun localSt' =>
      Comp.bind (Comp.emit .arrayWrite {st with localState := Function.update st.localState a (some localSt')}) fun st' =>
      Comp.bind (Comp.emit .arrayRead (st'.registered a)) fun registered =>
      if registered then Comp.pure st' else
        let f := I.familyOf a
        Comp.bind (Comp.emit .arrayRead (st'.familySFM f)) fun ofam =>
        match ofam with
        | none => Comp.pure st'
        | some fam =>
          Comp.bind (splitFindminSFM.findMin localSt'.sfm (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)) fun key =>
          Comp.bind (KeyEntry.compWithTopMin (st'.familyKeys f (I.familyPos a)) key.key) fun familyKey =>
          Comp.bind (splitFindminSFM.decrease fam (I.familyPos a) key.key) fun fam' =>
            Comp.emitN .arrayWrite 2
              { st' with
                familySFM := Function.update st'.familySFM f (some fam')
                familyKeys := Function.update st'.familyKeys f
                  (Function.update (st'.familyKeys f) (I.familyPos a) familyKey) }
  else Comp.pure st

noncomputable def ownerPostOfferList (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin (auxGraph D cert).n × ℝ) → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | (v, d) :: rest, st =>
    Comp.bind (ownerPostPending D cert hmst I v d st) fun st' => ownerPostOfferList I rest st'

/-- Consume exactly the newly emitted entries from one local cell visit. -/
noncomputable def ownerProcessEmissionLog (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    EmissionLog (I.bundle a).cap.D → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | (x, d) :: rest, st =>
    let u := (I.bundle a).cap.D.proj x
    Comp.bind (scanOwnerExits D cert I.exitIndex u d ((auxGraph D cert).adj u) []) fun offers =>
    Comp.bind (ownerPostOfferList D cert hmst I offers st) fun st' =>
      ownerProcessEmissionLog I a rest st'

/-- Visit an atom's persistent local state once in its current cell, then batch
its logged outside exits. Chronology places the destination cells strictly later. -/
noncomputable def ownerVisitAtomCell (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.emit .arrayRead (st.localState a)) fun os =>
  match os with
  | none => Comp.pure st
  | some localSt =>
    Comp.bind (visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi (st.deadline a) none (localSt, [])) fun res =>
    Comp.bind (Comp.emit .arrayWrite {st with localState := Function.update st.localState a (some res.1)}) fun st' =>
      ownerProcessEmissionLog D cert hmst I a res.2 st'

/-- Register the minimizing atom and split its family sequence into its left
run, isolated atom and right run. Boundary offers use actual additions and max. -/
noncomputable def ownerRegisterAtom (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) :
    Comp (List (EvalPiece (I.familySize f)) × OwnerSchedulerState D cert hmst I) :=
  let a := I.familyOrder f pos
  Comp.bind (Comp.realAdd z (I.diameter a)) fun expiry =>
  Comp.bind (Comp.emitN .arrayWrite 2
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a (expiry : WithTop ℝ) }) fun st1 =>
  Comp.bind
    (match st1.familySFM f with
    | none => Comp.pure st1
    | some sfm =>
      Comp.bind (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm) fun sfm1 =>
      Comp.bind (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
        splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1) fun sfm2 =>
        Comp.emit .arrayWrite {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}) fun st2 =>
  Comp.bind
    (if h : lo < pos.val then
      let leftAtom := I.familyOrder f ⟨pos.val - 1, by omega⟩
      Comp.bind (Comp.realAdd z (I.diameter a)) fun d1 =>
      Comp.bind (Comp.realAdd d1 (I.gap f (pos.val - 1))) fun d2 =>
      Comp.bind (Comp.realMax right d2) fun offer => ownerPostPending D cert hmst I (I.rep leftAtom) offer st2
    else Comp.pure st2) fun st3 =>
  Comp.bind
    (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
      let rightAtom := I.familyOrder f ⟨pos.val + 1, h.2⟩
      Comp.bind (Comp.realAdd z (I.diameter a)) fun d1 =>
      Comp.bind (Comp.realAdd d1 (I.gap f pos.val)) fun d2 =>
      Comp.bind (Comp.realMax right d2) fun offer => ownerPostPending D cert hmst I (I.rep rightAtom) offer st3
    else Comp.pure st3) fun st4 =>
    Comp.pure
      ((if lo < pos.val then [.unreg lo (pos.val - 1)] else []) ++ [.reg pos] ++
        (if pos.val < hi then [.unreg (pos.val + 1) hi] else []), st4)

/-- One actual family cursor traversal. Runs split only at a due minimum;
registered atoms persist until completion or their lasting inclusive deadline. -/
noncomputable def ownerScanFamily (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right : ℝ) :
    ℕ → List (EvalPiece (I.familySize f)) → List (EvalPiece (I.familySize f)) →
      OwnerSchedulerState D cert hmst I →
      Comp (List (EvalPiece (I.familySize f)) × OwnerSchedulerState D cert hmst I)
  | 0, doneRev, todo, st => Comp.pure (doneRev.reverse ++ todo, st)
  | _ + 1, doneRev, [], st => Comp.pure (doneRev.reverse, st)
  | fuel + 1, doneRev, .unreg lo hi :: rest, st =>
    if hlo : lo < I.familySize f then
      match st.familySFM f with
      | none => ownerScanFamily I f left right fuel (.unreg lo hi :: doneRev) rest st
      | some sfm =>
        Comp.bind (splitFindminSFM.findMin sfm ⟨lo, hlo⟩) fun key =>
        Comp.bind (checkDue left right ⊤ key.key) fun due =>
        match due with
        | none => ownerScanFamily I f left right fuel (.unreg lo hi :: doneRev) rest st
        | some z =>
          if lo ≤ key.idx.val ∧ key.idx.val ≤ hi then
            Comp.bind (ownerRegisterAtom D cert hmst I f right z lo hi key.idx st) fun res =>
              ownerScanFamily I f left right fuel doneRev (res.1 ++ rest) res.2
          else ownerScanFamily I f left right fuel (.unreg lo hi :: doneRev) rest st
    else ownerScanFamily I f left right fuel (.unreg lo hi :: doneRev) rest st
  | fuel + 1, doneRev, .reg pos :: rest, st =>
    let a := I.familyOrder f pos
    Comp.bind (ownerVisitAtomCell D cert hmst I a left right st) fun st1 =>
    Comp.bind (KeyEntry.compWithTopLe (right : WithTop ℝ) (st1.deadline a)) fun beforeDeadline =>
    let retired := match st1.localState a with
      | none => false
      | some localSt => match localSt.status (I.localRoot a) with | .retired => true | _ => false
    if retired || !beforeDeadline then ownerScanFamily I f left right fuel doneRev rest st1
    else ownerScanFamily I f left right fuel (.reg pos :: doneRev) rest st1

noncomputable def ownerRunActivation (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.emit .arrayRead (st.pieces cell.family)) fun pieces =>
  Comp.bind (ownerScanFamily D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] pieces st) fun res =>
    Comp.emit .arrayWrite {res.2 with pieces := Function.update res.2.pieces cell.family res.1}

noncomputable def ownerRunActivationList (I : OwnerSchedulerIndex D cert hmst) :
    List (OwnerFamilyActivation I.F) → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | cell :: rest, st =>
    Comp.bind (ownerRunActivation D cert hmst I cell st) fun st' => ownerRunActivationList I rest st'

/-- Only the current marker's activation list is traversed. -/
noncomputable def ownerRunMarkers (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M) → OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | marker :: rest, st =>
    Comp.bind (Comp.emit .arrayRead (I.activations marker)) fun cells =>
    Comp.bind (ownerRunActivationList D cert hmst I cells st) fun st' => ownerRunMarkers I rest st'

/-- Empty allocated arrays, before any local or family sequence is installed. -/
def ownerEmptyState (I : OwnerSchedulerIndex D cert hmst) : OwnerSchedulerState D cert hmst I where
  localState := fun _ => none
  familySFM := fun _ => none
  familyKeys := fun _ _ => ⊤
  pieces := fun _ => []
  registered := fun _ => false
  deadline := fun _ => ⊤

noncomputable def ownerInitializeLocals (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.A) → OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | a :: rest, st =>
    Comp.bind (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)) fun localSt =>
    Comp.bind (Comp.emit .arrayWrite {st with localState := Function.update st.localState a (some localSt)}) fun st' =>
      ownerInitializeLocals I rest st'

noncomputable def ownerInitializeFamilies (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.F) → OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | f :: rest, st =>
    Comp.bind (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)) fun sfm =>
    Comp.bind (Comp.emitN .arrayWrite 3
      { st with
        familySFM := Function.update st.familySFM f (some sfm)
        pieces := Function.update st.pieces f [.unreg 0 (I.familySize f - 1)] }) fun st' =>
      ownerInitializeFamilies I rest st'

/-- Post the precomputed feasible owner-tree bounds, without evaluating J. -/
noncomputable def ownerSeedUpperBounds (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin (auxGraph D cert).n) → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | v :: rest, st =>
    Comp.bind (Comp.emit .arrayRead (I.exitIndex.upper v)) fun upper =>
    Comp.bind (ownerPostPending D cert hmst I v upper st) fun st' => ownerSeedUpperBounds I rest st'

/-- Direct root offers are actual original auxiliary edge weights. -/
noncomputable def ownerSeedRootEdges (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin (auxGraph D cert).m) → OwnerSchedulerState D cert hmst I →
      Comp (OwnerSchedulerState D cert hmst I)
  | [], st => Comp.pure st
  | e :: rest, st =>
    Comp.bind (Comp.emitN .arrayRead 3
      ((auxGraph D cert).u e, (auxGraph D cert).v e, (auxGraph D cert).w e)) fun fields =>
    Comp.bind (Comp.emit .wordCmp (decide (fields.1 = auxRoot D cert))) fun forward =>
    let v := if forward then fields.2.1 else fields.1
    Comp.bind (ownerPostPending D cert hmst I v fields.2.2 st) fun st' => ownerSeedRootEdges I rest st'

noncomputable def ownerInitialize (I : OwnerSchedulerIndex D cert hmst) :
    Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.emitN .arrayWrite
    (3 * I.A + 2 * I.F + ∑ f : Fin I.F, I.familySize f) (ownerEmptyState D cert hmst I)) fun st0 =>
  Comp.bind (ownerInitializeLocals D cert hmst I (List.finRange I.A) st0) fun st1 =>
  Comp.bind (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1) fun st2 =>
  Comp.bind (ownerSeedUpperBounds D cert hmst I (List.finRange (auxGraph D cert).n) st2) fun st3 =>
    ownerSeedRootEdges D cert hmst I ((auxGraph D cert).adj (auxRoot D cert)) st3

noncomputable def ownerExtractCopies (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a) :
    List (Fin (I.bundle a).cap.D.N) → (Fin (auxGraph D cert).n → WithTop ℝ) →
      Comp (Fin (auxGraph D cert).n → WithTop ℝ)
  | [], arr => Comp.pure arr
  | x :: rest, arr =>
    Comp.bind (Comp.emitN .arrayRead 2 ((I.bundle a).cap.D.proj x, localSt.emitted x)) fun fields =>
    Comp.bind (Comp.emit .arrayRead (arr fields.1)) fun old =>
    Comp.bind (KeyEntry.compWithTopMin old fields.2) fun value =>
    Comp.bind (Comp.emit .arrayWrite (Function.update arr fields.1 value)) fun arr' =>
      ownerExtractCopies I a localSt rest arr'

noncomputable def ownerExtractAtoms (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) :
    List (Fin I.A) → (Fin (auxGraph D cert).n → WithTop ℝ) → Comp (Fin (auxGraph D cert).n → WithTop ℝ)
  | [], arr => Comp.pure arr
  | a :: rest, arr =>
    Comp.bind (Comp.emit .arrayRead (st.localState a)) fun os =>
    match os with
    | none => ownerExtractAtoms I st rest arr
    | some localSt =>
      Comp.bind (ownerExtractCopies D cert hmst I a localSt (List.finRange (I.bundle a).cap.D.N) arr) fun arr' =>
        ownerExtractAtoms I st rest arr'

/-- Run the actual activation-driven scheduler and extract minima from the
emitted copies. The common auxiliary root is assigned its exact zero label. -/
noncomputable def ownerDistancesWithIndex (I : OwnerSchedulerIndex D cert hmst) :
    Comp (Fin (auxGraph D cert).n → WithTop ℝ) :=
  Comp.bind (ownerInitialize D cert hmst I) fun st0 =>
  Comp.bind (ownerRunMarkers D cert hmst I I.markerOrder st0) fun stF =>
  Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => (⊤ : WithTop ℝ))) fun arr0 =>
  Comp.bind (ownerExtractAtoms D cert hmst I stF (List.finRange I.A) arr0) fun arr =>
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
    Comp.emit .arrayWrite (Function.update arr (auxRoot D cert) (zero : WithTop ℝ))

end SSSP.Auxiliary
