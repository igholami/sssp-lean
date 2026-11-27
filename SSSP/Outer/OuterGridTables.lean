import SSSP.Outer.OuterGridCtx
import SSSP.Outer.OuterBaseWitnesses
import SSSP.Outer.WitnessedStateArgminCorrectness
import SSSP.Outer.StoredMacroNameMinimumSpec
import SSSP.Primitives.DependentTable

/-! Per-block tables for Lemma 8.4, all computed from returned arrays:
1. per-block `θ` minimizers (attachment flag and minimizing state),
2. per-block scales `s_U = min r`, and per-block state counts,
3. compressed macro names (least weight per dictionary index),
4. per-block names `a_U` read through the attaining-macro pointer of `B_0`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-! ### Ordinary-block index of every stored state -/

/-- Block index of every packed augmented state; special states use the extra last slot. -/
noncomputable def outerOrdBlockIdx (i : Fin (Fintype.card (AugState D cert hmst))) :
    Fin ((outerRadialParams D cert hmst).numBlocks + 1) :=
  match (outerStateEquiv D cert hmst).symm i with
  | .ord z => ((outerRadialParams D cert hmst).blockOf z).castSucc
  | .treeIn _ => Fin.last _
  | .treeOut _ => Fin.last _

theorem outerOrdBlockIdx_castSucc (i : Fin (Fintype.card (AugState D cert hmst)))
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    outerOrdBlockIdx D cert hmst i = B.castSucc ↔
      ∃ z, (outerStateEquiv D cert hmst).symm i = .ord z ∧ (outerRadialParams D cert hmst).blockOf z = B := by
  unfold outerOrdBlockIdx
  cases h : (outerStateEquiv D cert hmst).symm i with
  | ord z =>
    simp only [Fin.castSucc_inj]
    constructor
    · intro hb; exact ⟨z, rfl, hb⟩
    · rintro ⟨z', hz', hb⟩; cases hz'; exact hb
  | treeIn v =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun hh => (Fin.castSucc_ne_last B) hh.symm
  | treeOut v =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun hh => (Fin.castSucc_ne_last B) hh.symm

theorem outerOrdBlockIdx_ord (z : StateVertex (outerRadialParams D cert hmst)) :
    outerOrdBlockIdx D cert hmst (outerStateEquiv D cert hmst (.ord z)) =
      ((outerRadialParams D cert hmst).blockOf z).castSucc := by
  unfold outerOrdBlockIdx
  rw [Equiv.symm_apply_apply]

/-- A fixed ordinary state used only for blocks without a finite attachment. -/
noncomputable def outerFallbackState : StateVertex (outerRadialParams D cert hmst) :=
  (outerRadialParams D cert hmst).inNativeState ⟨0, G.n_pos⟩

/-- Decode a stored state identifier as an ordinary state. -/
noncomputable def outerDecodeOrd (i : Fin (Fintype.card (AugState D cert hmst))) :
    StateVertex (outerRadialParams D cert hmst) :=
  match (outerStateEquiv D cert hmst).symm i with
  | .ord z => z
  | .treeIn _ => outerFallbackState D cert hmst
  | .treeOut _ => outerFallbackState D cert hmst

/-! ### Per-block attachment minimizers -/

/-- Returned per-block attachment minima with the identifier of a minimizing state. -/
noncomputable def buildOuterThetaArgmin (th : AugState D cert hmst → WithTop ℝ) :
    Comp (Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst)))) :=
  buildStateArgminTable (outerOrdBlockIdx D cert hmst)
    (fun i => th ((outerStateEquiv D cert hmst).symm i))

/-- Attachment flag read from a returned minimum register. -/
def outerHasAtt {n k : ℕ} (table : Fin (k + 1) → WitnessedMinimum (Fin n)) (B : Fin k) : Bool :=
  (table B.castSucc).isSome

/-- Minimizing state read from a returned minimum register. -/
noncomputable def outerMinState (table : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (B : Fin (outerRadialParams D cert hmst).numBlocks) : StateVertex (outerRadialParams D cert hmst) :=
  match table B.castSucc with
  | some (_, i) => outerDecodeOrd D cert hmst i
  | none => outerFallbackState D cert hmst

theorem outerThetaArgmin_some (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (w : ℝ) (i : Fin (Fintype.card (AugState D cert hmst)))
    (h : (buildOuterThetaArgmin D cert hmst th).val B.castSucc = some (w, i)) :
    ∃ z, (outerStateEquiv D cert hmst).symm i = .ord z ∧
      (outerRadialParams D cert hmst).blockOf z = B ∧
      augTheta D cert hmst (.ord z) = (w : WithTop ℝ) ∧
      ∀ z', (outerRadialParams D cert hmst).blockOf z' = B →
        augTheta D cert hmst (.ord z) ≤ augTheta D cert hmst (.ord z') := by
  subst hth
  obtain ⟨hb, hw, hmin⟩ := buildStateArgminTable_minimizer (outerOrdBlockIdx D cert hmst)
    (fun i => augTheta D cert hmst ((outerStateEquiv D cert hmst).symm i)) B.castSucc w i h
  obtain ⟨z, hz, hzB⟩ := (outerOrdBlockIdx_castSucc D cert hmst i B).mp hb
  refine ⟨z, hz, hzB, by simpa only [hz] using hw, fun z' hz' => ?_⟩
  have := hmin (outerStateEquiv D cert hmst (.ord z'))
    (by rw [outerOrdBlockIdx_ord, hz'])
  simpa only [hz, Equiv.symm_apply_apply] using this

theorem outerThetaArgmin_none (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (h : (buildOuterThetaArgmin D cert hmst th).val B.castSucc = none)
    (z : StateVertex (outerRadialParams D cert hmst)) (hz : (outerRadialParams D cert hmst).blockOf z = B) :
    augTheta D cert hmst (.ord z) = ⊤ := by
  subst hth
  have hs := (buildStateArgminTable_spec (outerOrdBlockIdx D cert hmst)
    (fun i => augTheta D cert hmst ((outerStateEquiv D cert hmst).symm i)) B.castSucc ⊤).mp
    (by change (⊤ : WithTop ℝ) ≤ WitnessedMinimum.value ((buildOuterThetaArgmin D cert hmst _).val B.castSucc)
        rw [h]; exact le_refl _)
  have := hs (outerStateEquiv D cert hmst (.ord z)) (by rw [outerOrdBlockIdx_ord, hz])
  simpa only [Equiv.symm_apply_apply, top_le_iff] using this

theorem outerHasAtt_iff (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    outerHasAtt (buildOuterThetaArgmin D cert hmst th).val B = true ↔
      ∃ z : StateVertex (outerRadialParams D cert hmst),
        (outerRadialParams D cert hmst).blockOf z = B ∧ augTheta D cert hmst (.ord z) < ⊤ := by
  unfold outerHasAtt
  cases h : (buildOuterThetaArgmin D cert hmst th).val B.castSucc with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro z hz
    rw [outerThetaArgmin_none D cert hmst th hth B h z hz]
    exact lt_irrefl _
  | some r =>
    rcases r with ⟨w, i⟩
    simp only [Option.isSome_some, true_iff]
    obtain ⟨z, _, hzB, hw, _⟩ := outerThetaArgmin_some D cert hmst th hth B w i h
    exact ⟨z, hzB, by rw [hw]; exact WithTop.coe_lt_top w⟩

theorem outerMinState_spec (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hB : outerHasAtt (buildOuterThetaArgmin D cert hmst th).val B = true) :
    (outerRadialParams D cert hmst).blockOf (outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B) = B ∧
    ∀ z : StateVertex (outerRadialParams D cert hmst), (outerRadialParams D cert hmst).blockOf z = B →
      augTheta D cert hmst (.ord (outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B)) ≤
        augTheta D cert hmst (.ord z) := by
  unfold outerHasAtt at hB
  unfold outerMinState
  cases h : (buildOuterThetaArgmin D cert hmst th).val B.castSucc with
  | none => rw [h] at hB; cases hB
  | some r =>
    rcases r with ⟨w, i⟩
    obtain ⟨z, hz, hzB, _, hmin⟩ := outerThetaArgmin_some D cert hmst th hth B w i h
    have hdec : outerDecodeOrd D cert hmst i = z := by
      unfold outerDecodeOrd; rw [hz]
    simp only [hdec]
    exact ⟨hzB, hmin⟩

theorem outerMinState_theta (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (w : ℝ) (i : Fin (Fintype.card (AugState D cert hmst)))
    (h : (buildOuterThetaArgmin D cert hmst th).val B.castSucc = some (w, i)) :
    (outerStateEquiv D cert hmst).symm i =
        .ord (outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B) ∧
      augTheta D cert hmst (.ord (outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B)) =
        (w : WithTop ℝ) := by
  obtain ⟨z, hz, _, hw, _⟩ := outerThetaArgmin_some D cert hmst th hth B w i h
  have hdec : outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B = z := by
    unfold outerMinState outerDecodeOrd; rw [h]; simp only [hz]
  rw [hdec]
  exact ⟨hz, hw⟩

theorem buildOuterThetaArgmin_cost (th : AugState D cert hmst → WithTop ℝ) :
    (buildOuterThetaArgmin D cert hmst th).cost ≤
      (outerRadialParams D cert hmst).numBlocks + 1 + 26 * Fintype.card (AugState D cert hmst) + 1 :=
  buildStateArgminTable_cost _ _

/-! ### Per-block scales `s_U` -/

/-- Radius register of every packed state (infinite on special states). -/
noncomputable def outerStateRadius (i : Fin (Fintype.card (AugState D cert hmst))) : WithTop ℝ :=
  match (outerStateEquiv D cert hmst).symm i with
  | .ord z => (D.r ((outerRadialParams D cert hmst).statePhys z) : WithTop ℝ)
  | .treeIn _ => ⊤
  | .treeOut _ => ⊤

/-- Returned per-block minimum radii. -/
noncomputable def buildOuterScaleArgmin :
    Comp (Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst)))) :=
  buildStateArgminTable (outerOrdBlockIdx D cert hmst) (outerStateRadius D cert hmst)

/-- Scale read from a returned minimum register. -/
def outerScaleOf {n k : ℕ} (table : Fin (k + 1) → WitnessedMinimum (Fin n)) (B : Fin k) : ℝ :=
  match table B.castSucc with
  | some (s, _) => s
  | none => 0

theorem outerScaleOf_eq (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    outerScaleOf (buildOuterScaleArgmin D cert hmst).val B = outerBlockScale D cert hmst B := by
  unfold outerScaleOf
  cases h : (buildOuterScaleArgmin D cert hmst).val B.castSucc with
  | none =>
    exfalso
    have hs := (buildStateArgminTable_spec (outerOrdBlockIdx D cert hmst)
      (outerStateRadius D cert hmst) B.castSucc ⊤).mp
      (by change (⊤ : WithTop ℝ) ≤ WitnessedMinimum.value ((buildOuterScaleArgmin D cert hmst).val B.castSucc)
          rw [h]; exact le_refl _)
    obtain ⟨z, hzB, _⟩ := outerBlockScale_attained D cert hmst B
    have := hs (outerStateEquiv D cert hmst (.ord z)) (by rw [outerOrdBlockIdx_ord, hzB])
    simp only [outerStateRadius, Equiv.symm_apply_apply, top_le_iff, WithTop.coe_ne_top] at this
  | some r =>
    rcases r with ⟨s, i⟩
    obtain ⟨hb, hw, hmin⟩ := buildStateArgminTable_minimizer (outerOrdBlockIdx D cert hmst)
      (outerStateRadius D cert hmst) B.castSucc s i h
    obtain ⟨z, hz, hzB⟩ := (outerOrdBlockIdx_castSucc D cert hmst i B).mp hb
    have hzr : D.r ((outerRadialParams D cert hmst).statePhys z) = s := by
      simp only [outerStateRadius, hz] at hw; exact_mod_cast hw
    apply le_antisymm
    · obtain ⟨z', hz'B, hrz'⟩ := outerBlockScale_attained D cert hmst B
      have := hmin (outerStateEquiv D cert hmst (.ord z')) (by rw [outerOrdBlockIdx_ord, hz'B])
      simp only [outerStateRadius, hz, Equiv.symm_apply_apply] at this
      rw [← hrz', ← hzr]; exact_mod_cast this
    · rw [← hzr]; exact outerBlockScale_le D cert hmst hzB

theorem buildOuterScaleArgmin_cost :
    (buildOuterScaleArgmin D cert hmst).cost ≤
      (outerRadialParams D cert hmst).numBlocks + 1 + 26 * Fintype.card (AugState D cert hmst) + 1 :=
  buildStateArgminTable_cost _ _

/-! ### Per-block state counts -/

/-- One pass of word increments counting the states of every block slot. -/
noncomputable def countIndexedStates {n k : ℕ} (block : Fin n → Fin k) :
    List (Fin n) → (Fin k → ℕ) → Comp (Fin k → ℕ)
  | [], counts => Comp.pure counts
  | v :: rest, counts =>
    Comp.bind (Comp.emit .arrayRead (block v)) fun B =>
    Comp.bind (Comp.emit .arrayRead (counts B)) fun old =>
    Comp.bind (Comp.emit .wordAdd (old + 1)) fun new =>
    Comp.bind (Comp.emit .arrayWrite (Function.update counts B new)) fun next =>
      countIndexedStates block rest next

theorem countIndexedStates_val {n k : ℕ} (block : Fin n → Fin k) (todo : List (Fin n))
    (counts : Fin k → ℕ) (B : Fin k) :
    (countIndexedStates block todo counts).val B =
      counts B + (todo.filter (fun v => decide (block v = B))).length := by
  induction todo generalizing counts with
  | nil => simp [countIndexedStates]
  | cons v rest ih =>
    simp only [countIndexedStates, Comp.bind_val', Comp.emit_val, ih, List.filter_cons]
    by_cases hv : block v = B
    · subst hv; simp only [Function.update_self, decide_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Function.update_of_ne (Ne.symm hv), hv, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem countIndexedStates_cost {n k : ℕ} (block : Fin n → Fin k) (todo : List (Fin n))
    (counts : Fin k → ℕ) :
    (countIndexedStates block todo counts).cost = 4 * todo.length := by
  induction todo generalizing counts with
  | nil => rfl
  | cons v rest ih =>
    simp only [countIndexedStates, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

/-- Returned per-block state counts. -/
noncomputable def buildOuterBlockCounts :
    Comp (Fin ((outerRadialParams D cert hmst).numBlocks + 1) → ℕ) :=
  Comp.bind (Comp.emitN .arrayWrite ((outerRadialParams D cert hmst).numBlocks + 1)
    (fun _ : Fin ((outerRadialParams D cert hmst).numBlocks + 1) => (0 : ℕ))) fun zero =>
    countIndexedStates (outerOrdBlockIdx D cert hmst) (List.finRange _) zero

theorem buildOuterBlockCounts_eq (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (buildOuterBlockCounts D cert hmst).val B.castSucc = blockSize (outerRadialParams D cert hmst) B := by
  simp only [buildOuterBlockCounts, Comp.bind_val', Comp.emitN_val, countIndexedStates_val, zero_add]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold blockSize blockStates
  apply Finset.card_bij (fun i _ => outerDecodeOrd D cert hmst i)
  · intro i hi
    simp only [List.toFinset_filter, List.toFinset_finRange, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq] at hi
    obtain ⟨z, hz, hzB⟩ := (outerOrdBlockIdx_castSucc D cert hmst i B).mp hi
    have hdec : outerDecodeOrd D cert hmst i = z := by unfold outerDecodeOrd; rw [hz]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdec, hzB]
  · intro i hi j hj hij
    simp only [List.toFinset_filter, List.toFinset_finRange, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq] at hi hj
    obtain ⟨z, hz, _⟩ := (outerOrdBlockIdx_castSucc D cert hmst i B).mp hi
    obtain ⟨z', hz', _⟩ := (outerOrdBlockIdx_castSucc D cert hmst j B).mp hj
    have h1 : outerDecodeOrd D cert hmst i = z := by unfold outerDecodeOrd; rw [hz]
    have h2 : outerDecodeOrd D cert hmst j = z' := by unfold outerDecodeOrd; rw [hz']
    rw [h1, h2] at hij
    subst hij
    exact (outerStateEquiv D cert hmst).symm.injective (hz.trans hz'.symm)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨outerStateEquiv D cert hmst (.ord z), ?_, ?_⟩
    · simp only [List.toFinset_filter, List.toFinset_finRange, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq, outerOrdBlockIdx_ord, hz]
    · unfold outerDecodeOrd; rw [Equiv.symm_apply_apply]

theorem buildOuterBlockCounts_cost :
    (buildOuterBlockCounts D cert hmst).cost =
      (outerRadialParams D cert hmst).numBlocks + 1 + 4 * Fintype.card (AugState D cert hmst) := by
  simp only [buildOuterBlockCounts, Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val,
    countIndexedStates_cost, List.length_finRange]

/-! ### Compressed macro names -/

/-- Stored record of a pruned edge for name compression: endpoints, weight, macro flag and
dictionary pointer. -/
noncomputable def outerNameRecordSpec (e : Fin (outerPrunedGraph D cert hmst).m) :
    StoredOuterEdge (outerPrunedGraph D cert hmst).n (outerPrunedGraph D cert hmst).m cert.dict.length :=
  ⟨e, (outerPrunedGraph D cert hmst).u e, (outerPrunedGraph D cert hmst).v e,
    (outerPrunedGraph D cert hmst).w e, (outerRadialParams D cert hmst).isMacro e, 0,
    if h : (outerRadialParams D cert hmst).isMacro e = true then some (outerMacroDictIdx D cert hmst e h)
    else none⟩

/-- Copy the name records of all listed pruned edges. -/
noncomputable def readOuterNameRecords :
    List (Fin (outerPrunedGraph D cert hmst).m) →
      Comp (List (StoredOuterEdge (outerPrunedGraph D cert hmst).n (outerPrunedGraph D cert hmst).m
        cert.dict.length))
  | [] => Comp.pure []
  | e :: rest =>
    Comp.bind (Comp.emitN .arrayRead 5 (outerNameRecordSpec D cert hmst e)) fun record =>
    Comp.bind (readOuterNameRecords rest) fun tail =>
      Comp.emit .arrayWrite (record :: tail)

theorem readOuterNameRecords_val (todo : List (Fin (outerPrunedGraph D cert hmst).m)) :
    (readOuterNameRecords D cert hmst todo).val = todo.map (outerNameRecordSpec D cert hmst) := by
  induction todo with
  | nil => rfl
  | cons e rest ih => simp only [readOuterNameRecords, Comp.bind_val', Comp.emitN_val, Comp.emit_val, ih,
      List.map_cons]

theorem readOuterNameRecords_cost (todo : List (Fin (outerPrunedGraph D cert hmst).m)) :
    (readOuterNameRecords D cert hmst todo).cost = 6 * todo.length := by
  induction todo with
  | nil => rfl
  | cons e rest ih =>
    simp only [readOuterNameRecords, Comp.bind_cost', Comp.emitN_cost, Comp.emit_cost, ih,
      List.length_cons]
    omega

/-- Returned compressed-name registers: the least weight of every used dictionary name. -/
noncomputable def buildOuterNameTable : Comp (Fin cert.dict.length → Option ℝ) :=
  Comp.bind (readOuterNameRecords D cert hmst (List.finRange _)) buildStoredNameMinima

theorem buildOuterNameTable_cost :
    (buildOuterNameTable D cert hmst).cost ≤ cert.dict.length + 16 * (outerPrunedGraph D cert hmst).m := by
  have h := buildStoredNameMinima_cost (readOuterNameRecords D cert hmst (List.finRange _)).val
  rw [readOuterNameRecords_val, List.length_map, List.length_finRange] at h
  simp only [buildOuterNameTable, Comp.bind_cost', readOuterNameRecords_cost, List.length_finRange]
  rw [readOuterNameRecords_val]
  omega

theorem buildOuterNameTable_eq (idx : Fin cert.dict.length) :
    (buildOuterNameTable D cert hmst).val idx =
      if (macroEdgesWithIdx D cert hmst idx).Nonempty then some (compressedName D cert hmst idx) else none := by
  let records := (List.finRange (outerPrunedGraph D cert hmst).m).map (outerNameRecordSpec D cert hmst)
  have hval : (buildOuterNameTable D cert hmst).val idx = storedNameMinimum records idx := by
    simp only [buildOuterNameTable, Comp.bind_val', readOuterNameRecords_val, buildStoredNameMinima_val]
    rfl
  have hs := storedNameMinimum_spec records idx
  have hmembership : ∀ w, (∃ r ∈ records, StoredNameMatches r idx ∧ r.weight = w) ↔
      ∃ e ∈ macroEdgesWithIdx D cert hmst idx, (outerPrunedGraph D cert hmst).w e = w := by
    intro w
    constructor
    · rintro ⟨r, hr, ⟨hm, hn⟩, hw⟩
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      simp only [outerNameRecordSpec] at hm hn hw
      rw [dif_pos hm] at hn
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, Option.some.inj hn⟩, hw⟩
    · rintro ⟨e, he, hw⟩
      obtain ⟨hm, hi⟩ := (Finset.mem_filter.mp he).2
      refine ⟨outerNameRecordSpec D cert hmst e, List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩,
        ⟨hm, ?_⟩, hw⟩
      simp only [outerNameRecordSpec, dif_pos hm, hi]
  rw [hval]
  cases hc : storedNameMinimum records idx with
  | none =>
    simp only [hc, StoredNameMinimumSpec] at hs
    rw [if_neg]
    rintro ⟨e, he⟩
    obtain ⟨r, hr, hm, _⟩ := (hmembership _).mpr ⟨e, he, rfl⟩
    exact hs r hr hm
  | some w =>
    simp only [hc, StoredNameMinimumSpec] at hs
    obtain ⟨e, he, hw⟩ := (hmembership w).mp hs.1
    have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty := ⟨e, he⟩
    rw [if_pos hne]
    apply congrArg some
    unfold compressedName
    rw [dif_pos hne]
    apply le_antisymm
    · have hmem := Finset.min'_mem ((macroEdgesWithIdx D cert hmst idx).image
        (outerPrunedGraph D cert hmst).w) (hne.image _)
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨r, hr, hm, hrw⟩ := (hmembership _).mpr ⟨e', he', heq⟩
      exact (hs.2 r hr hm).trans_eq hrw
    · rw [← hw]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

/-! ### Per-block names through the attaining macro pointer of `B_0` -/

/-- Specification of a stored block name: when the block has a finite attachment, the stored
pair is a used dictionary index together with its compressed name `a`, which satisfies
`a ≤ θ(z_U) < F a` for the stored minimizing state `z_U`. -/
def OuterBlockNameSpec (hasAtt : Bool) (zU : StateVertex (outerRadialParams D cert hmst))
    (entry : Option (Fin cert.dict.length × ℝ)) : Prop :=
  hasAtt = true → ∃ idx a, entry = some (idx, a) ∧
    (macroEdgesWithIdx D cert hmst idx).Nonempty ∧ compressedName D cert hmst idx = a ∧ 0 < a ∧
    ∀ th : ℝ, augTheta D cert hmst (.ord zU) = (th : WithTop ℝ) → a ≤ th ∧ th < outerF D cert * a

/-- Read the dictionary pointer of a stored macro edge. -/
noncomputable def outerMacroPointer (e : Fin (outerPrunedGraph D cert hmst).m) :
    Option (Fin cert.dict.length) :=
  if h : (outerRadialParams D cert hmst).isMacro e = true then some (outerMacroDictIdx D cert hmst e h)
  else none

/-- Per-block name: follow the stored minimizing state to its augmented block, select the
attaining macro pointer of `B_0 = max(I_0, O_0)` and read its compressed name. -/
noncomputable def readOuterBlockName
    (thetaArgmin : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (incoming outgoing : Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m))
    (names : Fin cert.dict.length → Option ℝ)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Comp (Option (Fin cert.dict.length × ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (thetaArgmin B.castSucc)) fun entry =>
  Comp.bind (Comp.emit .branch entry) fun entry =>
    match entry with
    | none => Comp.pure none
    | some (_, i) =>
      Comp.bind (Comp.emit .arrayRead (augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i)))
        fun C =>
      Comp.bind (Comp.emit .arrayRead (incoming C)) fun inc =>
      Comp.bind (Comp.emit .arrayRead (outgoing C)) fun out =>
      Comp.bind (selectBaseWitness inc out) fun sel =>
        match sel with
        | none => Comp.pure none
        | some (_, e) =>
          Comp.bind (Comp.emit .arrayRead (outerMacroPointer D cert hmst e)) fun ptr =>
          Comp.bind (Comp.emit .branch ptr) fun ptr =>
            match ptr with
            | none => Comp.pure none
            | some idx =>
              Comp.bind (Comp.emit .arrayRead (names idx)) fun a =>
                match a with
                | none => Comp.pure none
                | some a => Comp.emit .arrayWrite (some (idx, a))

theorem readOuterBlockName_cost
    (thetaArgmin : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (incoming outgoing : Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m))
    (names : Fin cert.dict.length → Option ℝ)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (readOuterBlockName D cert hmst thetaArgmin incoming outgoing names B).cost ≤ 15 := by
  unfold readOuterBlockName
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  rcases thetaArgmin B.castSucc with _ | ⟨w, i⟩
  · simp
  · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    have hs := selectBaseWitness_cost (incoming (augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i)))
      (outgoing (augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i)))
    rcases (selectBaseWitness (incoming (augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i)))
      (outgoing (augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i)))).val with _ | ⟨w', e⟩
    · simp only [Comp.pure_cost]; omega
    · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      rcases outerMacroPointer D cert hmst e with _ | idx
      · simp only [Comp.pure_cost]; omega
      · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
        rcases names idx with _ | a
        · simp only [Comp.pure_cost]; omega
        · simp only [Comp.emit_cost]; omega

theorem readOuterBlockName_spec (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    OuterBlockNameSpec D cert hmst (outerHasAtt (buildOuterThetaArgmin D cert hmst th).val B)
      (outerMinState D cert hmst (buildOuterThetaArgmin D cert hmst th).val B)
      (readOuterBlockName D cert hmst (buildOuterThetaArgmin D cert hmst th).val
        (buildOuterIncomingWitnesses D cert hmst).val (buildOuterOutgoingWitnesses D cert hmst).val
        (buildOuterNameTable D cert hmst).val B).val := by
  intro hB
  let table := (buildOuterThetaArgmin D cert hmst th).val
  unfold outerHasAtt at hB
  obtain ⟨⟨w, i⟩, hti⟩ := Option.isSome_iff_exists.mp hB
  obtain ⟨hzi, hzw⟩ := outerMinState_theta D cert hmst th hth B w i hti
  set zU := outerMinState D cert hmst table B with hzU
  set C := augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i) with hC
  have hCz : C = augBlockOf D cert hmst (.ord zU) := by rw [hC, hzi]
  let inc := (buildOuterIncomingWitnesses D cert hmst).val C
  let out := (buildOuterOutgoingWitnesses D cert hmst).val C
  have hinc : WitnessedMinimum.value inc = augI_0 D cert hmst (.ord zU) := by
    change WitnessedMinimum.value ((buildOuterIncomingWitnesses D cert hmst).val C) = _
    rw [hCz]; exact buildOuterIncomingWitnesses_value D cert hmst _
  have hout : WitnessedMinimum.value out = augO_0 D cert hmst (.ord zU) := by
    change WitnessedMinimum.value ((buildOuterOutgoingWitnesses D cert hmst).val C) = _
    rw [hCz]; exact buildOuterOutgoingWitnesses_value D cert hmst _
  have hb0_lt : augB_0 D cert hmst (.ord zU) < ⊤ :=
    (outer_bottleneck D cert hmst (.ord zU)).1.mpr (by rw [hzw]; exact WithTop.coe_lt_top w)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb0_lt)
  have hsel_val : WitnessedMinimum.value (selectBaseWitness inc out).val = (b0 : WithTop ℝ) := by
    rw [selectBaseWitness_value, hinc, hout]; exact hb0.symm
  obtain ⟨⟨b0', e⟩, hsel⟩ : ∃ r, (selectBaseWitness inc out).val = some r := by
    cases h : (selectBaseWitness inc out).val with
    | none => rw [h] at hsel_val; exact absurd hsel_val WithTop.top_ne_coe
    | some r => exact ⟨r, rfl⟩
  have hb0' : b0' = b0 := by
    rw [hsel] at hsel_val; exact WithTop.coe_injective hsel_val
  subst hb0'
  have hor := selectBaseWitness_origin inc out b0' e hsel
  have hme : (outerRadialParams D cert hmst).isMacro e = true ∧ (outerPrunedGraph D cert hmst).w e = b0' := by
    rcases hor with h | h
    · exact buildOuterIncomingWitnesses_origin D cert hmst C b0' e h
    · exact buildOuterOutgoingWitnesses_origin D cert hmst C b0' e h
  let idx := outerMacroDictIdx D cert hmst e hme.1
  have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hme.1, rfl⟩⟩
  have hptr : outerMacroPointer D cert hmst e = some idx := by
    unfold outerMacroPointer; rw [dif_pos hme.1]
  have hname : (buildOuterNameTable D cert hmst).val idx = some (compressedName D cert hmst idx) := by
    rw [buildOuterNameTable_eq, if_pos hne]
  refine ⟨idx, compressedName D cert hmst idx, ?_, hne, rfl, ?_, ?_⟩
  · unfold readOuterBlockName
    simp only [Comp.bind_val', Comp.emit_val]
    change (match table B.castSucc with
      | none => Comp.pure none
      | some (_, i) => _).val = _
    have hti' : table B.castSucc = some (w, i) := hti
    rw [hti']
    simp only [Comp.bind_val', Comp.emit_val]
    change (match (selectBaseWitness inc out).val with
      | none => Comp.pure none
      | some (_, e) => _).val = _
    rw [hsel]
    simp only [Comp.bind_val', Comp.emit_val, hptr, hname]
  · obtain ⟨hpos, _, _⟩ := outerMacroName_bounds D cert hmst e hme.1
    exact hpos
  · intro th' hth'
    have := compressedName_bounds_of_base_witness D cert hmst hth' hb0.symm e hme.1 hme.2
    exact this

end SSSP.Outer
