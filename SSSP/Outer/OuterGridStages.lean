import SSSP.Outer.OuterGridSupports
import SSSP.Outer.CountedOuterGridFuel

/-! Certified stages of the Lemma 8.4 grid construction: the support grid, the per-name grid
ranges and the per-block cutoffs, each returned together with its erased specification. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

/-- Package a computation with the equation identifying its returned value (same trace). -/
def certifyComp {α : Type} (c : Comp α) : Comp {x : α // x = c.val} := ⟨⟨c.val, rfl⟩, c.trace⟩

@[simp] theorem certifyComp_cost {α : Type} (c : Comp α) : (certifyComp c).cost = c.cost := rfl

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Hypotheses on the stored block tables consumed by the support stage. -/
structure OuterSupportInputs {nb k : ℕ} (aligned : Fin nb → Bool) (entry : Fin nb → Option (Fin k × ℝ))
    (scale : Fin nb → ℝ) (names : Fin k → Option ℝ) : Prop where
  name_pos : ∀ idx a, names idx = some a → 0 < a
  entry_name : ∀ B idx a, entry B = some (idx, a) → names idx = some a
  aligned_entry : ∀ B, aligned B = true → (entry B).isSome = true
  aligned_bounds : ∀ B idx a, aligned B = true → entry B = some (idx, a) →
    0 < scale B ∧ a ≤ outerF D cert ^ 2 * scale B ∧ scale B ≤ outerF D cert ^ 3 * a

theorem outerF_ge_one : (1 : ℝ) ≤ outerF D cert := by linarith [outerF_ge_two D cert]

/-- Properties of the lowered support starts. -/
theorem lowerOuterSupports_props {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names) (idx : Fin k) :
    let lo := (lowerOuterSupports aligned entry scale (List.finRange nb) names).val
    ((names idx).isSome = true → (lo idx).isSome = true) ∧
    ∀ l, lo idx = some l → ∃ a, names idx = some a ∧ 0 < l ∧ l ≤ a ∧ a ≤ outerF D cert ^ 2 * l ∧
      ∀ B, outerAlignedName aligned entry B = some idx → l ≤ scale B := by
  intro lo
  have hv : lo idx = (((List.finRange nb).filter fun B => decide (outerAlignedName aligned entry B = some idx)).map
      scale).foldl (fun acc s => insertNameMinimum s acc) (names idx) :=
    lowerOuterSupports_val aligned entry scale _ names idx
  obtain ⟨h1, h2⟩ := foldl_insertNameMinimum_spec
    (((List.finRange nb).filter fun B => decide (outerAlignedName aligned entry B = some idx)).map scale) (names idx)
  rw [← hv] at h1 h2
  refine ⟨h1, fun l hl => ?_⟩
  obtain ⟨hor, hall, hle0⟩ := h2 l hl
  have hF1 := outerF_ge_one D cert
  -- every aligned block of this name certifies its own name register
  have hmemB : ∀ B, outerAlignedName aligned entry B = some idx →
      aligned B = true ∧ ∃ a, entry B = some (idx, a) := by
    intro B hB
    unfold outerAlignedName at hB
    split_ifs at hB with ha
    · obtain ⟨⟨j, a⟩, he, hj⟩ := Option.map_eq_some_iff.mp hB
      exact ⟨ha, a, by rw [he]; simp only at hj; rw [hj]⟩
  have hall' : ∀ B, outerAlignedName aligned entry B = some idx → l ≤ scale B := by
    intro B hB
    exact hall _ (List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_finRange B, decide_eq_true hB⟩, rfl⟩)
  rcases hor with hnl | hin
  · have ha := H.name_pos idx l hnl
    refine ⟨l, hnl, ha, le_refl _, ?_, hall'⟩
    have : (1 : ℝ) ≤ outerF D cert ^ 2 := one_le_pow₀ hF1
    nlinarith
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hin
    have hB' : outerAlignedName aligned entry B = some idx := of_decide_eq_true (List.mem_filter.mp hB).2
    obtain ⟨hal, a, he⟩ := hmemB B hB'
    have hna := H.entry_name B idx a he
    obtain ⟨hpos, hle, _⟩ := H.aligned_bounds B idx a hal he
    exact ⟨a, hna, hpos, hle0 a hna, hle, hall'⟩

theorem buildUniformWidthGrid_len (width : ℕ) (xs : List (ℝ × ℝ))
    (hpos : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hw : ∀ p ∈ xs, p.2 ≤ p.1*(2:ℝ)^width) :
    (buildUniformWidthGrid width xs hpos hw).val.val.len ≤ (width + 1) * xs.length := by
  let sorted := (SSSP.Routing.mergeSortComp Prod.fst xs).val
  have hperm := SSSP.Routing.mergeSortComp_perm Prod.fst xs
  have hp : ∀ p ∈ sorted, 0 < p.1 ∧ p.1 ≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hwidth : ∀ p ∈ sorted, p.2 ≤ p.1*(2:ℝ)^width := fun p hp => hw p (hperm.mem_iff.mp hp)
  have hpoints := componentGridPoints_length_uniform width ((width+1)*xs.length) sorted hp hwidth
  rw [hperm.length_eq, ← mergeIntervalsTraced_val] at hpoints
  exact hpoints

/-- Output of the support stage. -/
structure OuterSupportGrid {nb k : ℕ} (aligned : Fin nb → Bool) (entry : Fin nb → Option (Fin k × ℝ))
    (scale : Fin nb → ℝ) (names : Fin k → Option ℝ) where
  lo : Fin k → Option ℝ
  lo_eq : lo = (lowerOuterSupports aligned entry scale (List.finRange nb) names).val
  supports : List (ℝ × ℝ)
  supports_eq : supports = ((List.finRange G.m).filter fun e => decide (e ∈ D.cutEdges)).map
      (fun e => (G.w e, G.w e)) ++ (List.finRange k).filterMap (nameSupportSpec D cert lo names)
  grid : DoublingGrid
  covers : ∀ p ∈ supports, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
    ∃ i : Fin grid.len, grid.base i ≤ x ∧ x < 2 * grid.base i
  grid_len : grid.len ≤ (5 * outerFExp D cert + 1) * supports.length

theorem outerSupports_bounds {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names) (lo : Fin k → Option ℝ)
    (hlo : lo = (lowerOuterSupports aligned entry scale (List.finRange nb) names).val)
    (p : ℝ × ℝ)
    (hp : p ∈ ((List.finRange G.m).filter fun e => decide (e ∈ D.cutEdges)).map
      (fun e => (G.w e, G.w e)) ++ (List.finRange k).filterMap (nameSupportSpec D cert lo names)) :
    0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 * (2 : ℝ) ^ (5 * outerFExp D cert) := by
  have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * outerFExp D cert) := one_le_pow₀ (by norm_num)
  rcases List.mem_append.mp hp with hc | hn
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    have hw := G.w_pos e
    refine ⟨hw, le_refl _, ?_⟩
    simp only; nlinarith
  · obtain ⟨idx, _, hs⟩ := List.mem_filterMap.mp hn
    unfold nameSupportSpec at hs
    cases hl : lo idx with
    | none => rw [hl] at hs; simp at hs
    | some l =>
      cases ha : names idx with
      | none => rw [hl, ha] at hs; simp at hs
      | some a =>
        rw [hl, ha] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        rw [hlo] at hl
        obtain ⟨a', ha', hlpos, hla, hal, _⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
        rw [ha] at ha'
        cases ha'
        have hF1 := outerF_ge_one D cert
        have hF3 : (1 : ℝ) ≤ outerF D cert ^ 3 := one_le_pow₀ hF1
        have hapos : 0 < a := lt_of_lt_of_le hlpos hla
        refine ⟨hlpos, ?_, ?_⟩
        · simp only; nlinarith
        · simp only
          have hpow : (2 : ℝ) ^ (5 * outerFExp D cert) = outerF D cert ^ 3 * outerF D cert ^ 2 := by
            rw [outerF_eq_pow, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
          rw [hpow]
          have hF3nn : 0 ≤ outerF D cert ^ 3 := by positivity
          nlinarith

/-- Lower the support starts, collect all supports and build the merged global grid. -/
noncomputable def buildOuterSupportGrid {nb k : ℕ} (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (names : Fin k → Option ℝ)
    (H : OuterSupportInputs D cert aligned entry scale names) :
    Comp (OuterSupportGrid D cert aligned entry scale names) :=
  Comp.bind (certifyComp (lowerOuterSupports aligned entry scale (List.finRange nb) names)) fun lo =>
  Comp.bind (certifyComp (collectNameSupports D cert lo.val names (List.finRange k))) fun ns =>
  Comp.bind (certifyComp (collectCorridorSupports D ns.val (List.finRange G.m))) fun sup =>
    have hsup : sup.val = ((List.finRange G.m).filter fun e => decide (e ∈ D.cutEdges)).map
        (fun e => (G.w e, G.w e)) ++ (List.finRange k).filterMap (nameSupportSpec D cert lo.val names) := by
      rw [sup.property, collectCorridorSupports_val, ns.property, collectNameSupports_val]
    have hb : ∀ p ∈ sup.val, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 * (2 : ℝ) ^ (5 * outerFExp D cert) :=
      fun p hp => outerSupports_bounds D cert H lo.val lo.property p (hsup ▸ hp)
    Comp.bind (certifyComp (buildCountedOuterUniformGrid D cert sup.val
      (fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩) (fun p hp => (hb p hp).2.2))) fun grid =>
      Comp.pure ⟨lo.val, lo.property, sup.val, hsup, grid.val.val, grid.val.property,
        by rw [grid.property,buildCountedOuterUniformGrid_val]; exact buildUniformWidthGrid_len _ _ _ _⟩

theorem nameSupports_length {k : ℕ} (lo names : Fin k → Option ℝ) :
    ((List.finRange k).filterMap (nameSupportSpec D cert lo names)).length ≤ k := by
  have := List.length_filterMap_le (nameSupportSpec D cert lo names) (List.finRange k)
  rwa [List.length_finRange] at this

theorem corridorSupports_length :
    (((List.finRange G.m).filter fun e => decide (e ∈ D.cutEdges)).map (fun e => (G.w e, G.w e))).length =
      D.cutEdges.card := by
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext e; simp

theorem buildOuterSupportGrid_cost {nb k : ℕ} (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (names : Fin k → Option ℝ)
    (H : OuterSupportInputs D cert aligned entry scale names) :
    let len := D.cutEdges.card + k
    (buildOuterSupportGrid D cert aligned entry scale names H).cost ≤
      100*(10 * nb + (6 + 3 * outerFExp D cert) * k + 5 * G.m +
        (3 * Nat.clog 2 (len + 2) * len + (15 + 25 * outerFExp D cert) * len)) := by
  intro len
  let loC := lowerOuterSupports aligned entry scale (List.finRange nb) names
  let nsC := collectNameSupports D cert loC.val names (List.finRange k)
  let supC := collectCorridorSupports D nsC.val (List.finRange G.m)
  have h1 : loC.cost ≤ 10 * nb := by
    have := lowerOuterSupports_cost aligned entry scale (List.finRange nb) names
    rwa [List.length_finRange] at this
  have h2 : nsC.cost ≤ 100*((6 + 3 * outerFExp D cert) * k) := by
    have := collectNameSupports_cost D cert loC.val names (List.finRange k)
    rwa [List.length_finRange] at this
  have h3 : supC.cost ≤ 5 * G.m := by
    have := collectCorridorSupports_cost D nsC.val (List.finRange G.m)
    rwa [List.length_finRange] at this
  have hsup : supC.val = ((List.finRange G.m).filter fun e => decide (e ∈ D.cutEdges)).map
      (fun e => (G.w e, G.w e)) ++ (List.finRange k).filterMap (nameSupportSpec D cert loC.val names) := by
    change (collectCorridorSupports D nsC.val (List.finRange G.m)).val = _
    rw [collectCorridorSupports_val, collectNameSupports_val]
  have hlen : supC.val.length ≤ len := by
    rw [hsup, List.length_append, corridorSupports_length]
    have := nameSupports_length D cert loC.val names
    omega
  have hb : ∀ p ∈ supC.val, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1 * (2 : ℝ) ^ (5 * outerFExp D cert) :=
    fun p hp => outerSupports_bounds D cert H loC.val rfl p (hsup ▸ hp)
  have hgen : ∀ (hp : ∀ p ∈ supC.val, 0 < p.1 ∧ p.1 ≤ p.2)
      (hw : ∀ p ∈ supC.val, p.2 ≤ p.1 * (2 : ℝ) ^ (5 * outerFExp D cert)),
      (buildCountedOuterUniformGrid D cert supC.val hp hw).cost ≤
        100*(3 * Nat.clog 2 (len + 2) * len + (15 + 25 * outerFExp D cert) * len) := by
    intro hp hw
    have hg := buildCountedOuterUniformGrid_cost D cert supC.val hp hw
    have hclog : Nat.clog 2 (supC.val.length + 2) ≤ Nat.clog 2 (len + 2) := Nat.clog_mono_right 2 (by omega)
    have e1 : 3 * Nat.clog 2 (supC.val.length + 2) * supC.val.length ≤ 3 * Nat.clog 2 (len + 2) * len :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hclog) hlen
    have e2 : (15+25*outerFExp D cert)*supC.val.length≤
        (15+25*outerFExp D cert)*len := Nat.mul_le_mul_left _ hlen
    omega
  simp only [buildOuterSupportGrid, Comp.bind_cost', certifyComp_cost, Comp.pure_cost, add_zero]
  change loC.cost + (nsC.cost + (supC.cost + _)) ≤ _
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hgen _ _) _) _) _) ?_
  omega

/-! ### Per-name grid ranges -/

theorem readNameRange_none {k : ℕ} (grid : DoublingGrid) (lo names : Fin k → Option ℝ) (idx : Fin k)
    (h : lo idx = none ∨ names idx = none) :
    (readNameRange D cert grid lo names idx).val = none := by
  unfold readNameRange
  rcases h with h | h <;> simp only [Comp.bind_val', Comp.emit_val, h, Comp.pure_val] <;>
    rcases lo idx <;> rfl

/-- Range specification: the stored index range contains the class of every value of the
name's support, and it spans at most `5c + 1` grid positions. -/
def OuterRangeSpec {k : ℕ} (grid : DoublingGrid) (lo names : Fin k → Option ℝ) (idx : Fin k)
    (r : Option (ℕ × ℕ)) : Prop :=
  (∀ l a, lo idx = some l → names idx = some a → ∃ i j, r = some (i, j) ∧
    ∀ x : ℝ, l ≤ x → x ≤ outerF D cert ^ 3 * a → ∀ c : Fin grid.len,
      grid.base c ≤ x → x < 2 * grid.base c → i ≤ c.val ∧ c.val ≤ j) ∧
  (∀ i j, r = some (i, j) → j - i ≤ 5 * outerFExp D cert + 1)

theorem readNameRange_spec {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names) (idx : Fin k) :
    OuterRangeSpec D cert S.grid S.lo names idx (readNameRange D cert S.grid S.lo names idx).val := by
  -- membership of a name support and classes of its endpoints
  have hcls : ∀ l a, S.lo idx = some l → names idx = some a →
      ∃ il ih : Fin S.grid.len, S.grid.base il ≤ l ∧ l < 2 * S.grid.base il ∧
        S.grid.base ih ≤ outerF D cert ^ 3 * a ∧ outerF D cert ^ 3 * a < 2 * S.grid.base ih ∧
        (readNameRange D cert S.grid S.lo names idx).val = some (il.val, ih.val) ∧
        0 < l ∧ l ≤ outerF D cert ^ 3 * a ∧ outerF D cert ^ 3 * a ≤ l * (2 : ℝ) ^ (5 * outerFExp D cert) := by
    intro l a hl ha
    have hmem : (l, outerF D cert ^ 3 * a) ∈ S.supports := by
      rw [S.supports_eq]
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [nameSupportSpec, hl, ha]⟩
    have hb := outerSupports_bounds D cert H S.lo S.lo_eq _ (S.supports_eq ▸ hmem)
    obtain ⟨il, h1, h2⟩ := S.covers _ hmem l (le_refl _) hb.2.1
    obtain ⟨ih, h3, h4⟩ := S.covers _ hmem _ hb.2.1 (le_refl _)
    refine ⟨il, ih, h1, h2, h3, h4, ?_, hb.1, hb.2.1, hb.2.2⟩
    rw [readNameRange_val D cert S.grid S.lo names idx l a hl ha,
      classifyStoredGrid_correct S.grid 0 S.grid.len l il h1 h2 (Nat.zero_le _) (le_of_lt il.isLt),
      classifyStoredGrid_correct S.grid 0 S.grid.len _ ih h3 h4 (Nat.zero_le _) (le_of_lt ih.isLt)]
  constructor
  · intro l a hl ha
    obtain ⟨il, ih, h1, h2, h3, h4, hr, _, _, _⟩ := hcls l a hl ha
    refine ⟨il.val, ih.val, hr, fun x hx1 hx2 c hc1 hc2 => ⟨?_, ?_⟩⟩
    · exact S.grid.class_mono h1 h2 hc1 hc2 hx1
    · exact S.grid.class_mono hc1 hc2 h3 h4 hx2
  · intro i j hr
    cases hl : S.lo idx with
    | none => rw [readNameRange_none D cert S.grid S.lo names idx (Or.inl hl)] at hr; cases hr
    | some l =>
      cases ha : names idx with
      | none => rw [readNameRange_none D cert S.grid S.lo names idx (Or.inr ha)] at hr; cases hr
      | some a =>
        obtain ⟨il, ih, h1, h2, h3, h4, hr', hlpos, hle, hw⟩ := hcls l a hl ha
        rw [hr'] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hmono : il.val ≤ ih.val := S.grid.class_mono h1 h2 h3 h4 hle
        have hpow := S.grid.base_pow_le il ih hmono
        have hbase := S.grid.base_pos il
        have hlt : (2 : ℝ) ^ (ih.val - il.val) < (2 : ℝ) ^ (5 * outerFExp D cert + 1) := by
          rw [pow_succ]
          have : (2 : ℝ) ^ (ih.val - il.val) * S.grid.base il <
              (2 : ℝ) ^ (5 * outerFExp D cert) * 2 * S.grid.base il := by
            have h5 : (0 : ℝ) < (2 : ℝ) ^ (5 * outerFExp D cert) := by positivity
            nlinarith
          exact lt_of_mul_lt_mul_right this (le_of_lt hbase)
        have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega

/-- Materialize all per-name ranges with their specifications. -/
noncomputable def buildOuterNameRanges {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names) :
    Comp (∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) :=
  buildDependentTable fun idx =>
    let r := readNameRange D cert S.grid S.lo names idx
    { val := ⟨r.val, readNameRange_spec D cert H S idx⟩, trace := r.trace }

theorem buildOuterNameRanges_cost {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names) :
    (buildOuterNameRanges D cert H S).cost ≤
      100*(k * (3 * outerFExp D cert + 10 * (Nat.clog 2 (S.grid.len + 2) + 1) + 7)) := by
  unfold buildOuterNameRanges
  rw [buildDependentTable_cost]
  have hs : ∀ l : List (Fin k), (l.map fun idx => (readNameRange D cert S.grid S.lo names idx).cost).sum ≤
      100*(l.length * (3 * outerFExp D cert + 10 * (Nat.clog 2 (S.grid.len + 2) + 1) + 5)) := by
    intro l
    induction l with
    | nil => simp
    | cons idx rest ih =>
      have := readNameRange_cost D cert S.grid S.lo names idx
      simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
  have := hs (List.finRange k)
  rw [List.length_finRange] at this
  change 2 * k + ((List.finRange k).map fun idx => (readNameRange D cert S.grid S.lo names idx).cost).sum ≤ _
  nlinarith

/-! ### Per-block cutoffs -/

/-- Cutoff specification. -/
def OuterCutoffSpec {nb : ℕ} (grid : DoublingGrid) (aligned : Fin nb → Bool) (scale : Fin nb → ℝ)
    (B : Fin nb) (c : ℝ) : Prop :=
  (aligned B = true → ∃ j : Fin grid.len, c = grid.base j ∧ grid.base j ≤ scale B ∧ scale B < 2 * grid.base j) ∧
  (aligned B = false → c = scale B)

theorem readOuterCutoff_spec {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) (B : Fin nb) :
    OuterCutoffSpec S.grid aligned scale B
      (readOuterCutoff S.grid aligned entry scale (fun idx => (ranges idx).val) B).val := by
  constructor
  · intro hal
    obtain ⟨⟨idx, a⟩, he⟩ := Option.isSome_iff_exists.mp (H.aligned_entry B hal)
    have hname : outerAlignedName aligned entry B = some idx := by
      simp [outerAlignedName, hal, he]
    have hna := H.entry_name B idx a he
    obtain ⟨hspos, _, hsup⟩ := H.aligned_bounds B idx a hal he
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
      ((lowerOuterSupports_props D cert H idx).1 (by rw [hna]; rfl))
    rw [← S.lo_eq] at hl
    obtain ⟨_, _, _, _, _, hlB⟩ := (lowerOuterSupports_props D cert H idx).2 l (S.lo_eq ▸ hl)
    have hls : l ≤ scale B := hlB B hname
    obtain ⟨i, j, hr, hcls⟩ := (ranges idx).property.1 l a hl hna
    have hmem : (l, outerF D cert ^ 3 * a) ∈ S.supports := by
      rw [S.supports_eq]
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [nameSupportSpec, hl, hna]⟩
    obtain ⟨c, hc1, hc2⟩ := S.covers _ hmem (scale B) hls hsup
    obtain ⟨hic, hcj⟩ := hcls (scale B) hls hsup c hc1 hc2
    have hcl := classifyStoredGrid_correct S.grid i j (scale B) c hc1 hc2 hic hcj
    refine ⟨c, ?_, hc1, hc2⟩
    unfold readOuterCutoff
    simp only [Comp.bind_val', Comp.emit_val, hname]
    change (match (ranges idx).val with
      | none => Comp.emit .realCopy (scale B)
      | some (i, j) => _).val = _
    rw [hr]
    simp only [Comp.bind_val', hcl, c.isLt, ↓reduceDIte, Comp.emit_val]
  · intro hal
    have hname : outerAlignedName aligned entry B = none := by simp [outerAlignedName, hal]
    unfold readOuterCutoff
    simp only [Comp.bind_val', Comp.emit_val, hname]

/-- Materialize all per-block cutoffs with their specifications. -/
noncomputable def buildOuterCutoffs {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) :
    Comp (∀ B, {c : ℝ // OuterCutoffSpec S.grid aligned scale B c}) :=
  buildDependentTable fun B =>
    let r := readOuterCutoff S.grid aligned entry scale (fun idx => (ranges idx).val) B
    { val := ⟨r.val, readOuterCutoff_spec D cert H S ranges B⟩, trace := r.trace }

theorem buildOuterCutoffs_cost {nb k : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
    {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) :
    (buildOuterCutoffs D cert H S ranges).cost ≤
      nb * (32 * Nat.clog 2 (5 * outerFExp D cert + 3) + 56) := by
  unfold buildOuterCutoffs
  rw [buildDependentTable_cost]
  have hw : ∀ idx i j, (ranges idx).val = some (i, j) → j - i ≤ 5 * outerFExp D cert + 1 :=
    fun idx i j h => (ranges idx).property.2 i j h
  have hs : ∀ l : List (Fin nb),
      (l.map fun B => (readOuterCutoff S.grid aligned entry scale (fun idx => (ranges idx).val) B).cost).sum ≤
        l.length * (32 * Nat.clog 2 (5 * outerFExp D cert + 3) + 54) := by
    intro l
    induction l with
    | nil => simp
    | cons B rest ih =>
      have := readOuterCutoff_cost S.grid aligned entry scale (fun idx => (ranges idx).val)
        (5 * outerFExp D cert + 1) hw B
      have e : 5 * outerFExp D cert + 1 + 2 = 5 * outerFExp D cert + 3 := by ring
      rw [e] at this
      simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith
  have := hs (List.finRange nb)
  rw [List.length_finRange] at this
  change 2 * nb + ((List.finRange nb).map fun B =>
    (readOuterCutoff S.grid aligned entry scale (fun idx => (ranges idx).val) B).cost).sum ≤ _
  nlinarith

/-- A coarse analysis envelope for existing grid-budget sums. The actual
cutoff trace is bounded above by `buildOuterCutoffs_cost`, including controls. -/
theorem buildOuterCutoffs_cost_coarse {nb k : ℕ} {aligned : Fin nb → Bool}
    {entry : Fin nb → Option (Fin k × ℝ)} {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) :
    (buildOuterCutoffs D cert H S ranges).cost ≤
      100*(nb*(5*Nat.clog 2 (5*outerFExp D cert+3)+13)) :=by
  have bound:=buildOuterCutoffs_cost D cert H S ranges
  nlinarith

end SSSP.Outer
