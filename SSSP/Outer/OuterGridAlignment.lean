import SSSP.Outer.OuterFArithmetic
import SSSP.Outer.OuterGridTables
import SSSP.Primitives.MedianPruningRun
import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.ArrayScatter
import SSSP.Primitives.WordMultiply
import SSSP.Primitives.WordClog
import SSSP.Model.ControlPrimitives

/-! Alignment classification of Lemma 8.4. Stored block names are grouped by their
dictionary index; inside each name group the monotone test `a ≤ F^2 s_U` is decided by
median pruning, so only logarithmically many tests per group pay the `O(log F)` doublings
of multiplying by `F^2 = 2^(2c)`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-! ### Stored block-name table -/

/-- Spec carried by every stored block-name entry. -/
def OuterBlockNameEntry
    (thetaT : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (o : Option (Fin cert.dict.length × ℝ)) : Prop :=
  OuterBlockNameSpec D cert hmst (outerHasAtt thetaT B) (outerMinState D cert hmst thetaT B) o ∧
    (outerHasAtt thetaT B = false → o = none)

theorem readOuterBlockName_none
    (thetaT : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (incoming outgoing : Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m))
    (names : Fin cert.dict.length → Option ℝ)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (h : outerHasAtt thetaT B = false) :
    (readOuterBlockName D cert hmst thetaT incoming outgoing names B).val = none := by
  unfold outerHasAtt at h
  have hn : thetaT B.castSucc = none := Option.not_isSome_iff_eq_none.mp (by simp [h])
  unfold readOuterBlockName
  simp only [Comp.bind_val', Comp.emit_val, hn, Comp.pure_val]

/-- Materialize the stored block names, each with its erased specification. -/
noncomputable def buildOuterBlockNames (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst)
    (thetaT : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (hthetaT : thetaT = (buildOuterThetaArgmin D cert hmst th).val)
    (incoming outgoing : Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m))
    (hinc : incoming = (buildOuterIncomingWitnesses D cert hmst).val)
    (hout : outgoing = (buildOuterOutgoingWitnesses D cert hmst).val)
    (names : Fin cert.dict.length → Option ℝ) (hnames : names = (buildOuterNameTable D cert hmst).val) :
    Comp (∀ B, {o : Option (Fin cert.dict.length × ℝ) // OuterBlockNameEntry D cert hmst thetaT B o}) :=
  buildDependentTable fun B =>
    let r := readOuterBlockName D cert hmst thetaT incoming outgoing names B
    { val := ⟨r.val, by
        constructor
        · subst hthetaT hinc hout hnames
          exact readOuterBlockName_spec D cert hmst th hth B
        · exact readOuterBlockName_none D cert hmst thetaT incoming outgoing names B⟩
      trace := r.trace }

theorem buildOuterBlockNames_cost (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst)
    (thetaT : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (hthetaT : thetaT = (buildOuterThetaArgmin D cert hmst th).val)
    (incoming outgoing : Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m))
    (hinc : incoming = (buildOuterIncomingWitnesses D cert hmst).val)
    (hout : outgoing = (buildOuterOutgoingWitnesses D cert hmst).val)
    (names : Fin cert.dict.length → Option ℝ) (hnames : names = (buildOuterNameTable D cert hmst).val) :
    (buildOuterBlockNames D cert hmst th hth thetaT hthetaT incoming outgoing hinc hout names hnames).cost ≤
      17 * (outerRadialParams D cert hmst).numBlocks := by
  unfold buildOuterBlockNames
  rw [buildDependentTable_cost]
  have hs : ∀ l : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (l.map fun B => (readOuterBlockName D cert hmst thetaT incoming outgoing names B).cost).sum ≤
        15 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons B rest ih =>
      have := readOuterBlockName_cost D cert hmst thetaT incoming outgoing names B
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := hs (List.finRange _)
  rw [List.length_finRange] at this
  change 2 * _ + ((List.finRange _).map fun B =>
    (readOuterBlockName D cert hmst thetaT incoming outgoing names B).cost).sum ≤ _
  omega

/-- Name value of a stored entry (`0` when absent). -/
def outerEntryName {k : ℕ} : Option (Fin k × ℝ) → ℝ
  | some (_, a) => a
  | none => 0

/-! ### Alignment records grouped by name -/

/-- Collect `(name, s_U, U)` for every nonsingleton block with a stored name. -/
noncomputable def collectOuterAlignmentRecords {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ)) :
    List (Fin nb) → Comp (List (Fin k × ℝ × Fin nb))
  | [] => Comp.pure []
  | B :: rest =>
    Comp.bind (Comp.emit .arrayRead (counts B.castSucc)) fun count =>
    Comp.bind (Comp.emit .wordCmp (decide (2 ≤ count))) fun big =>
    Comp.bind (Comp.emit .branch big) fun big =>
      if big then
        Comp.bind (Comp.emit .arrayRead (entry B)) fun e =>
        Comp.bind (Comp.emit .branch e) fun e =>
          match e with
          | none => collectOuterAlignmentRecords counts scale entry rest
          | some (idx, _) =>
            Comp.bind (Comp.emit .arrayRead (outerScaleOf scale B)) fun s =>
            Comp.bind (collectOuterAlignmentRecords counts scale entry rest) fun tail =>
              Comp.emit .arrayWrite ((idx, s, B) :: tail)
      else collectOuterAlignmentRecords counts scale entry rest

theorem collectOuterAlignmentRecords_val {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (todo : List (Fin nb)) :
    (collectOuterAlignmentRecords counts scale entry todo).val =
      todo.filterMap (fun B => if 2 ≤ counts B.castSucc then
        (entry B).map (fun p => (p.1, outerScaleOf scale B, B)) else none) := by
  induction todo with
  | nil => rfl
  | cons B rest ih =>
    simp only [collectOuterAlignmentRecords, Comp.bind_val', Comp.emit_val, List.filterMap_cons]
    by_cases hb : 2 ≤ counts B.castSucc
    · simp only [hb, decide_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
      rcases entry B with _ | ⟨idx, a⟩
      · simp [ih]
      · simp [Comp.bind_val', Comp.emit_val, ih]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

theorem collectOuterAlignmentRecords_cost {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (todo : List (Fin nb)) :
    (collectOuterAlignmentRecords counts scale entry todo).cost ≤ 8 * todo.length := by
  induction todo with
  | nil => simp [collectOuterAlignmentRecords]
  | cons B rest ih =>
    simp only [collectOuterAlignmentRecords, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      List.length_cons]
    by_cases hb : 2 ≤ counts B.castSucc
    · simp only [hb, decide_true, ↓reduceIte, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      rcases entry B with _ | ⟨idx, a⟩
      · simp only; omega
      · simp only [Comp.bind_cost', Comp.emit_cost]; omega
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem collectOuterAlignmentRecords_length {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (todo : List (Fin nb)) :
    (collectOuterAlignmentRecords counts scale entry todo).val.length ≤ todo.length := by
  rw [collectOuterAlignmentRecords_val]; exact List.length_filterMap_le _ _

/-! ### Median-pruned alignment test inside each name group -/

/-- Monotone alignment test `key ≤ F^2 x`. -/
noncomputable def outerAlignmentTest (key x : ℝ) : Comp Bool :=
  Comp.bind (scaleByOuterF D cert 2 x) fun y => Comp.realLe key y

@[simp] theorem outerAlignmentTest_val (key x : ℝ) :
    (outerAlignmentTest D cert key x).val = decide (key ≤ outerF D cert ^ 2 * x) := by
  simp only [outerAlignmentTest, Comp.bind_val', scaleByOuterF_val, Comp.realLe, Comp.emit_val]

theorem outerAlignmentTest_cost (key x : ℝ) :
    (outerAlignmentTest D cert key x).cost ≤ 100*(2 * outerFExp D cert + 1) := by
  have h := scaleByOuterF_cost_le_large D cert 2 x (by omega)
  simp only [outerAlignmentTest,Comp.bind_cost',Comp.realLe_cost]
  omega

/-- Correctness contract of one classified name group. -/
def OuterAlignmentGroupSpec {nb : ℕ} (key : ℝ) (records : List (MedianRecord nb))
    (flags : List (Fin nb × Bool)) : Prop :=
  (flags.map Prod.fst).Perm (records.map Prod.snd) ∧
  (∀ r ∈ records, (r.2, decide (key ≤ outerF D cert ^ 2 * r.1)) ∈ flags) ∧
  (∀ B flag, (B, flag) ∈ flags → ∃ r ∈ records, r.2 = B ∧ flag = decide (key ≤ outerF D cert ^ 2 * r.1))

/-- Classify one name group by median pruning. -/
noncomputable def readOuterAlignmentGroup {nb k : ℕ} (names : Fin k → Option ℝ)
    (groups : Fin k → List (MedianRecord nb)) (idx : Fin k) :
    Comp {flags : List (Fin nb × Bool) //
      OuterAlignmentGroupSpec D cert ((names idx).getD 0) (groups idx) flags} :=
  let key := Comp.emit .arrayRead ((names idx).getD 0)
  let records := Comp.emit .arrayRead (groups idx)
  let run := runMedianPruning (outerAlignmentTest D cert key.val) records.val
  have hc := runMedianPruning_correct (outerAlignmentTest D cert key.val)
    (fun x => key.val ≤ outerF D cert ^ 2 * x) (outerAlignmentTest_val D cert key.val)
    (fun x y hxy hx => hx.trans (mul_le_mul_of_nonneg_left hxy (by positivity))) records.val
  { val := ⟨run.val, hc.1, hc.2.1, hc.2.2⟩
    trace := key.trace ++ records.trace ++ run.trace }

theorem readOuterAlignmentGroup_cost {nb k : ℕ} (names : Fin k → Option ℝ)
    (groups : Fin k → List (MedianRecord nb)) (idx : Fin k) :
    (readOuterAlignmentGroup D cert names groups idx).cost ≤
      1110 * (groups idx).length + (Nat.log 2 (groups idx).length + 1) * (100*(2 * outerFExp D cert + 1)) + 8 := by
  have h := runMedianPruning_cost (outerAlignmentTest D cert ((names idx).getD 0)) _
    (outerAlignmentTest_cost D cert ((names idx).getD 0)) (groups idx)
  unfold readOuterAlignmentGroup
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  change 1 + 1 + (runMedianPruning (outerAlignmentTest D cert ((names idx).getD 0)) (groups idx)).cost ≤ _
  omega

/-! ### Scatter the returned flags -/

/-- Write every returned group flag into the per-block alignment array. -/
noncomputable def markOuterAligned {nb k : ℕ}
    (flags : Fin k → List (Fin nb × Bool)) :
    List (Fin k) → (Fin nb → Bool) → Comp (Fin nb → Bool)
  | [], out => Comp.pure out
  | idx :: rest, out =>
    Comp.bind (Comp.emit .arrayRead (flags idx)) fun group =>
    Comp.bind (scatterArray Prod.fst Prod.snd group out) fun next =>
      markOuterAligned flags rest next

theorem markOuterAligned_cost {nb k : ℕ} (flags : Fin k → List (Fin nb × Bool))
    (todo : List (Fin k)) (out : Fin nb → Bool) :
    (markOuterAligned flags todo out).cost = todo.length + 3 * (todo.map fun idx => (flags idx).length).sum := by
  induction todo generalizing out with
  | nil => rfl
  | cons idx rest ih =>
    simp only [markOuterAligned, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, scatterArray_cost, ih,
      List.length_cons, List.map_cons, List.sum_cons]
    ring

theorem scatterArray_consistent {nb : ℕ} (xs : List (Fin nb × Bool)) (out : Fin nb → Bool)
    (B : Fin nb) (v : Bool) (hv : ∀ x ∈ xs, x.1 = B → x.2 = v) :
    (scatterArray Prod.fst Prod.snd xs out).val B = if ∃ x ∈ xs, x.1 = B then v else out B := by
  induction xs generalizing out with
  | nil => simp [scatterArray]
  | cons x rest ih =>
    simp only [scatterArray, Comp.bind_val', Comp.emit_val]
    rw [ih _ (fun y hy => hv y (List.mem_cons_of_mem _ hy))]
    by_cases hx : x.1 = B
    · have hxv := hv x List.mem_cons_self hx
      subst hx
      simp only [Function.update_self, hxv]
      split_ifs <;> simp_all
    · rw [Function.update_of_ne (Ne.symm hx)]
      by_cases hr : ∃ y ∈ rest, y.1 = B
      · rw [if_pos hr, if_pos (by obtain ⟨y, hy, hyB⟩ := hr; exact ⟨y, List.mem_cons_of_mem _ hy, hyB⟩)]
      · rw [if_neg hr, if_neg]
        rintro ⟨y, hy, hyB⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx hyB
        · exact hr ⟨y, hy, hyB⟩

theorem markOuterAligned_val {nb k : ℕ} (flags : Fin k → List (Fin nb × Bool))
    (todo : List (Fin k)) (out : Fin nb → Bool) (B : Fin nb) (v : Bool)
    (hv : ∀ idx ∈ todo, ∀ x ∈ flags idx, x.1 = B → x.2 = v) :
    (markOuterAligned flags todo out).val B =
      if ∃ idx ∈ todo, ∃ x ∈ flags idx, x.1 = B then v else out B := by
  induction todo generalizing out with
  | nil => simp [markOuterAligned]
  | cons idx rest ih =>
    simp only [markOuterAligned, Comp.bind_val', Comp.emit_val]
    rw [ih _ (fun j hj => hv j (List.mem_cons_of_mem _ hj))]
    rw [scatterArray_consistent (flags idx) out B v (hv idx List.mem_cons_self)]
    by_cases hr : ∃ j ∈ rest, ∃ x ∈ flags j, x.1 = B
    · rw [if_pos hr, if_pos (by obtain ⟨j, hj, h⟩ := hr; exact ⟨j, List.mem_cons_of_mem _ hj, h⟩)]
    · rw [if_neg hr]
      by_cases hi : ∃ x ∈ flags idx, x.1 = B
      · rw [if_pos hi, if_pos ⟨idx, List.mem_cons_self, hi⟩]
      · rw [if_neg hi, if_neg]
        rintro ⟨j, hj, h⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi h
        · exact hr ⟨j, hj, h⟩

/-! ### The alignment stage -/

/-- Output of the alignment stage: grouped records, per-group flags, and the flag array. -/
structure OuterAlignment (nb k : ℕ) where
  records : List (Fin k × ℝ × Fin nb)
  groups : Fin k → List (MedianRecord nb)
  flags : Fin k → List (Fin nb × Bool)
  aligned : Fin nb → Bool

/-- Group the records by name, median-prune every group and scatter the flags. -/
noncomputable def buildOuterAlignment {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (names : Fin k → Option ℝ) : Comp (OuterAlignment nb k) :=
  Comp.bind (collectOuterAlignmentRecords counts scale entry (List.finRange nb)) fun records =>
  Comp.bind (buildBuckets (fun r : Fin k × ℝ × Fin nb => r.1) (fun r => r.2) records) fun groups =>
  Comp.bind (buildDependentTable (readOuterAlignmentGroup D cert names groups)) fun flags =>
  Comp.bind (Comp.emitN .arrayWrite nb (fun _ : Fin nb => false)) fun zero =>
  Comp.bind (markOuterAligned (fun idx => (flags idx).val) (List.finRange k) zero) fun aligned =>
    Comp.pure ⟨records, groups, fun idx => (flags idx).val, aligned⟩

theorem buildOuterAlignment_cost {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (names : Fin k → Option ℝ) :
    (buildOuterAlignment D cert counts scale entry names).cost ≤
      1130 * nb + k * ((Nat.log 2 nb + 1) * (100*(2 * outerFExp D cert + 1)) + 12) := by
  let records := (collectOuterAlignmentRecords counts scale entry (List.finRange nb)).val
  let groupsC := buildBuckets (fun r : Fin k × ℝ × Fin nb => r.1) (fun r => r.2) records
  let flagsC := buildDependentTable (readOuterAlignmentGroup D cert names groupsC.val)
  have hrec := collectOuterAlignmentRecords_cost counts scale entry (List.finRange nb)
  have hlen := collectOuterAlignmentRecords_length counts scale entry (List.finRange nb)
  rw [List.length_finRange] at hrec hlen
  change records.length ≤ nb at hlen
  have hbuck : groupsC.cost = k + 4 * records.length := buildBuckets_cost _ _ _
  have hsum : (∑ idx : Fin k, (groupsC.val idx).length) = records.length := by
    have h := bucket_sum_length (fun r : Fin k × ℝ × Fin nb => r.1) (fun r => r.2) records
    simpa only [groupsC, buildBuckets_val] using h
  have hsumL : ((List.finRange k).map fun idx => (groupsC.val idx).length).sum = records.length := by
    rw [← hsum, ← List.sum_ofFn, List.ofFn_eq_map]
  have hglen : ∀ idx, (groupsC.val idx).length ≤ nb := by
    intro idx
    have := Finset.single_le_sum (f := fun j : Fin k => (groupsC.val j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
    rw [hsum] at this; omega
  have hflags : flagsC.cost ≤ 2 * k + 1110 * records.length +
      k * ((Nat.log 2 nb + 1) * (100*(2 * outerFExp D cert + 1)) + 8) := by
    have hc := buildDependentTable_cost (readOuterAlignmentGroup D cert names groupsC.val)
    change flagsC.cost = _ at hc
    rw [hc]
    have hb : ∀ l : List (Fin k), (l.map fun idx => (readOuterAlignmentGroup D cert names groupsC.val idx).cost).sum ≤
        1110 * (l.map fun idx => (groupsC.val idx).length).sum +
          l.length * ((Nat.log 2 nb + 1) * (100*(2 * outerFExp D cert + 1)) + 8) := by
      intro l
      induction l with
      | nil => simp
      | cons idx rest ih =>
        have h1 := readOuterAlignmentGroup_cost D cert names groupsC.val idx
        have h2 : Nat.log 2 (groupsC.val idx).length ≤ Nat.log 2 nb := Nat.log_mono_right (hglen idx)
        have h3 : (Nat.log 2 (groupsC.val idx).length + 1) * (100*(2 * outerFExp D cert + 1)) ≤
            (Nat.log 2 nb + 1) * (100*(2 * outerFExp D cert + 1)) := Nat.mul_le_mul_right _ (by omega)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
    have := hb (List.finRange k)
    rw [hsumL, List.length_finRange] at this
    omega
  have hmark : ∀ (fl : (idx : Fin k) → {flags : List (Fin nb × Bool) //
      OuterAlignmentGroupSpec D cert ((names idx).getD 0) (groupsC.val idx) flags}) (out : Fin nb → Bool),
      (markOuterAligned (fun idx => (fl idx).val) (List.finRange k) out).cost ≤ k + 3 * records.length := by
    intro fl out
    rw [markOuterAligned_cost, List.length_finRange]
    have : ((List.finRange k).map fun idx => ((fl idx).val).length).sum = records.length := by
      rw [← hsumL]
      congr 1
      apply List.map_congr_left
      intro idx _
      have hp := (fl idx).property.1.length_eq
      simpa only [List.length_map] using hp
    omega
  simp only [buildOuterAlignment, Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  change (collectOuterAlignmentRecords counts scale entry (List.finRange nb)).cost +
    (groupsC.cost + (flagsC.cost + (nb + (markOuterAligned (fun idx => (flagsC.val idx).val)
      (List.finRange k) (fun _ => false)).cost))) ≤ _
  have hm := hmark flagsC.val (fun _ => false)
  set X := (Nat.log 2 nb + 1) * (100*(2 * outerFExp D cert + 1))
  have e1 : k * (X + 8) = k * X + 8 * k := by ring
  have e2 : k * (X + 12) = k * X + 12 * k := by ring
  rw [e1] at hflags
  rw [e2]
  omega

/-- Correctness of the returned alignment flags. -/
theorem buildOuterAlignment_aligned {nb k n : ℕ} (counts : Fin (nb + 1) → ℕ)
    (scale : Fin (nb + 1) → WitnessedMinimum (Fin n)) (entry : Fin nb → Option (Fin k × ℝ))
    (names : Fin k → Option ℝ)
    (hentry : ∀ B idx a, entry B = some (idx, a) → names idx = some a) (B : Fin nb) :
    (buildOuterAlignment D cert counts scale entry names).val.aligned B = true ↔
      2 ≤ counts B.castSucc ∧ (entry B).isSome = true ∧
        outerEntryName (entry B) ≤ outerF D cert ^ 2 * outerScaleOf scale B := by
  let records := (collectOuterAlignmentRecords counts scale entry (List.finRange nb)).val
  let groups := (buildBuckets (fun r : Fin k × ℝ × Fin nb => r.1) (fun r => r.2) records).val
  let flagsT := (buildDependentTable (readOuterAlignmentGroup D cert names groups)).val
  have hrecords : records = (List.finRange nb).filterMap (fun B => if 2 ≤ counts B.castSucc then
      (entry B).map (fun p => (p.1, outerScaleOf scale B, B)) else none) :=
    collectOuterAlignmentRecords_val counts scale entry _
  -- membership in the record list
  have hmem : ∀ (idx : Fin k) (s : ℝ) (C : Fin nb), (idx, s, C) ∈ records ↔
      2 ≤ counts C.castSucc ∧ ∃ a, entry C = some (idx, a) ∧ s = outerScaleOf scale C := by
    intro idx s C
    rw [hrecords, List.mem_filterMap]
    constructor
    · rintro ⟨C', _, hC'⟩
      split_ifs at hC' with hbig
      cases he : entry C' with
      | none => rw [he] at hC'; cases hC'
      | some p =>
        rw [he] at hC'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hC'
        obtain ⟨h1, h2, h3⟩ := hC'
        subst h3
        exact ⟨hbig, p.2, by rw [he, ← h1], h2.symm⟩
    · rintro ⟨hbig, a, he, hs⟩
      refine ⟨C, List.mem_finRange C, ?_⟩
      rw [if_pos hbig, he, hs]; rfl
  have hgroups : ∀ idx r, r ∈ groups idx ↔ (idx, r.1, r.2) ∈ records := by
    intro idx r
    rw [buildBuckets_mem]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      rcases e with ⟨i, s, C⟩
      simp only at h1 h2
      subst h1 h2
      exact he
    · intro h; exact ⟨(idx, r.1, r.2), h, rfl, rfl⟩
  -- the per-block test value
  let v : Bool := decide (outerEntryName (entry B) ≤ outerF D cert ^ 2 * outerScaleOf scale B)
  have hconsistent : ∀ idx ∈ List.finRange k, ∀ x ∈ (flagsT idx).val, x.1 = B → x.2 = v := by
    intro idx _ x hx hxB
    obtain ⟨r, hr, hrB, hflag⟩ := (flagsT idx).property.2.2 x.1 x.2 hx
    rw [hxB] at hrB
    have hrec := (hgroups idx r).mp hr
    rw [hrB] at hrec
    obtain ⟨_, a, he, hs⟩ := (hmem idx r.1 B).mp hrec
    have hkey : (names idx).getD 0 = a := by rw [hentry B idx a he]; rfl
    rw [hflag, hkey, hs]
    simp only [v, he, outerEntryName]
  have hval := markOuterAligned_val (fun idx => (flagsT idx).val) (List.finRange k)
    (fun _ => false) B v hconsistent
  change (markOuterAligned (fun idx => (flagsT idx).val) (List.finRange k) (fun _ => false)).val B = true ↔ _
  rw [hval]
  constructor
  · intro h
    split_ifs at h with hex
    · obtain ⟨idx, _, x, hx, hxB⟩ := hex
      obtain ⟨r, hr, hrB, _⟩ := (flagsT idx).property.2.2 x.1 x.2 hx
      rw [hxB] at hrB
      have hrec := (hgroups idx r).mp hr
      rw [hrB] at hrec
      obtain ⟨hbig, a, he, _⟩ := (hmem idx r.1 B).mp hrec
      refine ⟨hbig, by rw [he]; rfl, ?_⟩
      exact of_decide_eq_true h
  · rintro ⟨hbig, hsome, hle⟩
    obtain ⟨⟨idx, a⟩, he⟩ := Option.isSome_iff_exists.mp hsome
    have hrec : (idx, outerScaleOf scale B, B) ∈ records := (hmem _ _ _).mpr ⟨hbig, a, he, rfl⟩
    have hg : (outerScaleOf scale B, B) ∈ groups idx := (hgroups idx _).mpr hrec
    have hfl := (flagsT idx).property.2.1 _ hg
    rw [if_pos ⟨idx, List.mem_finRange idx, _, hfl, rfl⟩]
    exact decide_eq_true hle

/-- Fixed-factor comparison with the original grid work polynomial. -/
theorem buildOuterAlignment_cost_reference {nb k n : ℕ} (counts : Fin (nb+1)→ℕ)
    (scale : Fin (nb+1)→WitnessedMinimum (Fin n)) (entry : Fin nb→Option (Fin k×ℝ))
    (names : Fin k→Option ℝ) :
    (buildOuterAlignment D cert counts scale entry names).cost≤
      100*(1130*nb+k*((Nat.log 2 nb+1)*(2*outerFExp D cert+1)+9)) := by
  have h := buildOuterAlignment_cost D cert counts scale entry names
  nlinarith

end SSSP.Outer
