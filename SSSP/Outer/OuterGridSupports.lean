import SSSP.Outer.OuterGridAlignment
import SSSP.Local.GridWidthBounds
import SSSP.Local.GridClassification

/-! Supports, merged global grid and cutoffs of Lemma 8.4:
1. every aligned block lowers its name's support start to its scale (`O(1)` per block),
2. one support `[l, F^3 a]` per used name plus `[w, w]` per corridor edge,
3. the merged doubling grid over these supports (sorting `O(k)` supports),
4. per-name grid index ranges (one full binary search per name) and per aligned block one
   binary search inside its name's range of `O(log F)` positions, i.e. `O(1 + log log F)`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-! ### Lowered support starts -/

/-- Name of an aligned block (absent for unaligned blocks). -/
def outerAlignedName {nb k : ℕ} (aligned : Fin nb → Bool) (entry : Fin nb → Option (Fin k × ℝ))
    (B : Fin nb) : Option (Fin k) :=
  if aligned B = true then (entry B).map Prod.fst else none

/-- Fold the scales of aligned blocks into their names' support starts. -/
noncomputable def lowerOuterSupports {nb k : ℕ} (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) :
    List (Fin nb) → (Fin k → Option ℝ) → Comp (Fin k → Option ℝ)
  | [], lo => Comp.pure lo
  | B :: rest, lo =>
    Comp.bind (Comp.emit .arrayRead (aligned B)) fun al =>
    Comp.bind (Comp.emit .branch al) fun al =>
      if al then
        Comp.bind (Comp.emit .arrayRead (entry B)) fun e =>
        Comp.bind (Comp.emit .branch e) fun e =>
          match e with
          | none => lowerOuterSupports aligned entry scale rest lo
          | some (idx, _) =>
            Comp.bind (Comp.emit .arrayRead (scale B)) fun s =>
            Comp.bind (updateNameMinimum lo idx s) fun next =>
              lowerOuterSupports aligned entry scale rest next
      else lowerOuterSupports aligned entry scale rest lo

theorem lowerOuterSupports_val {nb k : ℕ} (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (todo : List (Fin nb))
    (lo : Fin k → Option ℝ) (idx : Fin k) :
    (lowerOuterSupports aligned entry scale todo lo).val idx =
      ((todo.filter fun B => decide (outerAlignedName aligned entry B = some idx)).map scale).foldl
        (fun acc s => insertNameMinimum s acc) (lo idx) := by
  induction todo generalizing lo with
  | nil => rfl
  | cons B rest ih =>
    simp only [lowerOuterSupports, Comp.bind_val', Comp.emit_val]
    by_cases ha : aligned B = true
    · simp only [ha, ↓reduceIte, Comp.bind_val', Comp.emit_val]
      cases he : entry B with
      | none =>
        have hn : outerAlignedName aligned entry B = none := by simp [outerAlignedName, ha, he]
        simp only [ih, List.filter_cons, hn, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      | some p =>
        rcases p with ⟨j, a⟩
        have hn : outerAlignedName aligned entry B = some j := by simp [outerAlignedName, ha, he]
        simp only [Comp.bind_val', Comp.emit_val, ih, updateNameMinimum_val, List.filter_cons, hn]
        by_cases hj : j = idx
        · subst hj; simp only [Function.update_self, decide_true, ↓reduceIte, List.map_cons, List.foldl_cons]
        · simp only [Function.update_of_ne (Ne.symm hj), Option.some.injEq, hj, decide_false,
            Bool.false_eq_true, ↓reduceIte]
    · have hn : outerAlignedName aligned entry B = none := by simp [outerAlignedName, ha]
      simp only [ha, Bool.false_eq_true, ↓reduceIte, ih, List.filter_cons, hn, reduceCtorEq,
        decide_false]

theorem lowerOuterSupports_cost {nb k : ℕ} (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (todo : List (Fin nb))
    (lo : Fin k → Option ℝ) :
    (lowerOuterSupports aligned entry scale todo lo).cost ≤ 10 * todo.length := by
  induction todo generalizing lo with
  | nil => simp [lowerOuterSupports]
  | cons B rest ih =>
    simp only [lowerOuterSupports, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    by_cases ha : aligned B = true
    · simp only [ha, ↓reduceIte, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      cases entry B with
      | none => simp only; have := ih lo; omega
      | some p =>
        rcases p with ⟨j, a⟩
        simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
        have h1 := updateNameMinimum_cost lo j (scale B)
        have h2 := ih (updateNameMinimum lo j (scale B)).val
        omega
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]; have := ih lo; omega

theorem foldl_insertNameMinimum_spec (xs : List ℝ) (o : Option ℝ) :
    (o.isSome = true → (xs.foldl (fun acc s => insertNameMinimum s acc) o).isSome = true) ∧
    ∀ l, xs.foldl (fun acc s => insertNameMinimum s acc) o = some l →
      (o = some l ∨ l ∈ xs) ∧ (∀ x ∈ xs, l ≤ x) ∧ (∀ l0, o = some l0 → l ≤ l0) := by
  induction xs generalizing o with
  | nil =>
    refine ⟨id, fun l h => ⟨Or.inl h, by simp, fun l0 h0 => ?_⟩⟩
    simp only [List.foldl_nil] at h; rw [h] at h0; cases h0; exact le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (insertNameMinimum x o)
    refine ⟨fun _ => ih1 (by cases o <;> rfl), fun l h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ih2 l h
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · cases o with
        | none => right; simp only [insertNameMinimum, Option.some.injEq] at h1; exact h1 ▸ List.mem_cons_self
        | some v =>
          simp only [insertNameMinimum, Option.some.injEq] at h1
          rcases min_choice x v with hm | hm
          · right; rw [← h1, hm]; exact List.mem_cons_self
          · left; rw [← h1, hm]
      · right; exact List.mem_cons_of_mem _ h1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · cases o with
        | none => exact h3 y rfl
        | some v => exact (h3 _ rfl).trans (min_le_left _ _)
      · exact h2 y hy
    · intro l0 h0
      subst h0
      exact (h3 _ rfl).trans (min_le_right _ _)

/-! ### Supports -/

/-- One support `[l, F^3 a]` for every name with a stored start `l` and name `a`. -/
noncomputable def collectNameSupports {k : ℕ} (lo names : Fin k → Option ℝ) :
    List (Fin k) → Comp (List (ℝ × ℝ))
  | [] => Comp.pure []
  | idx :: rest =>
    Comp.bind (Comp.emit .arrayRead (lo idx)) fun l =>
    Comp.bind (Comp.emit .branch l) fun l =>
      match l with
      | none => collectNameSupports lo names rest
      | some l =>
        Comp.bind (Comp.emit .arrayRead (names idx)) fun a =>
        Comp.bind (Comp.emit .branch a) fun a =>
          match a with
          | none => collectNameSupports lo names rest
          | some a =>
            Comp.bind (scaleByOuterF D cert 3 a) fun h =>
            Comp.bind (collectNameSupports lo names rest) fun tail =>
              Comp.emit .arrayWrite ((l, h) :: tail)

/-- Mathematical support of one name. -/
noncomputable def nameSupportSpec {k : ℕ} (lo names : Fin k → Option ℝ) (idx : Fin k) : Option (ℝ × ℝ) :=
  match lo idx, names idx with
  | some l, some a => some (l, outerF D cert ^ 3 * a)
  | _, _ => none

theorem collectNameSupports_val {k : ℕ} (lo names : Fin k → Option ℝ) (todo : List (Fin k)) :
    (collectNameSupports D cert lo names todo).val = todo.filterMap (nameSupportSpec D cert lo names) := by
  induction todo with
  | nil => rfl
  | cons idx rest ih =>
    rw [List.filterMap_cons]
    simp only [collectNameSupports, Comp.bind_val', Comp.emit_val]
    cases hl : lo idx with
    | none =>
      have hs : nameSupportSpec D cert lo names idx = none := by simp [nameSupportSpec, hl]
      simp only [hs, ih]
    | some l =>
      simp only [Comp.bind_val', Comp.emit_val]
      cases ha : names idx with
      | none =>
        have hs : nameSupportSpec D cert lo names idx = none := by simp [nameSupportSpec, hl, ha]
        simp only [hs, ih]
      | some a =>
        have hs : nameSupportSpec D cert lo names idx = some (l, outerF D cert ^ 3 * a) := by
          simp [nameSupportSpec, hl, ha]
        simp only [Comp.bind_val', Comp.emit_val, scaleByOuterF_val, ih, hs]

theorem collectNameSupports_cost {k : ℕ} (lo names : Fin k → Option ℝ) (todo : List (Fin k)) :
    (collectNameSupports D cert lo names todo).cost ≤ 100*((6 + 3 * outerFExp D cert) * todo.length) := by
  induction todo with
  | nil => simp [collectNameSupports]
  | cons idx rest ih =>
    simp only [collectNameSupports, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases lo idx with
    | none => nlinarith
    | some l =>
      simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      cases names idx with
      | none => nlinarith
      | some a =>
        have hs := scaleByOuterF_cost_le_large D cert 3 a (by omega)
        simp only [Comp.bind_cost', Comp.emit_cost]
        nlinarith

/-- Prepend one support `[w, w]` for every corridor (cut) edge to a returned support list. -/
noncomputable def collectCorridorSupports (tail : List (ℝ × ℝ)) :
    List (Fin G.m) → Comp (List (ℝ × ℝ))
  | [] => Comp.pure tail
  | e :: rest =>
    Comp.bind (Comp.emit .arrayRead (decide (e ∈ D.cutEdges))) fun cut =>
    Comp.bind (Comp.emit .branch cut) fun cut =>
      if cut then
        Comp.bind (Comp.emit .arrayRead (G.w e)) fun w =>
        Comp.bind (collectCorridorSupports tail rest) fun rest' =>
          Comp.emit .arrayWrite ((w, w) :: rest')
      else collectCorridorSupports tail rest

theorem collectCorridorSupports_val (tail : List (ℝ × ℝ)) (todo : List (Fin G.m)) :
    (collectCorridorSupports D tail todo).val =
      (todo.filter fun e => decide (e ∈ D.cutEdges)).map (fun e => (G.w e, G.w e)) ++ tail := by
  induction todo with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectCorridorSupports, Comp.bind_val', Comp.emit_val, List.filter_cons]
    by_cases he : e ∈ D.cutEdges
    · simp [he, Comp.bind_val', Comp.emit_val, ih]
    · simp [he, ih]

theorem collectCorridorSupports_cost (tail : List (ℝ × ℝ)) (todo : List (Fin G.m)) :
    (collectCorridorSupports D tail todo).cost ≤ 5 * todo.length := by
  induction todo with
  | nil => simp [collectCorridorSupports]
  | cons e rest ih =>
    simp only [collectCorridorSupports, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    by_cases he : e ∈ D.cutEdges
    · simp only [he, decide_true, ↓reduceIte, Comp.bind_cost', Comp.emit_cost]; omega
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Grid index ranges and cutoffs -/

theorem _root_.SSSP.Local.DoublingGrid.base_pow_le (grid : DoublingGrid) (i j : Fin grid.len) (hij : i.val ≤ j.val) :
    (2 : ℝ) ^ (j.val - i.val) * grid.base i ≤ grid.base j := by
  have hgen : ∀ d (a : Fin grid.len) (ha : a.val + d < grid.len),
      (2 : ℝ) ^ d * grid.base a ≤ grid.base ⟨a.val + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := grid.disjoint_step ⟨a.val + d, by omega⟩ (by simp only; omega)
      have heq : (⟨a.val + d + 1, by omega⟩ : Fin grid.len) = ⟨a.val + (d + 1), ha⟩ :=
        Fin.ext (by simp only; omega)
      rw [heq] at h2
      rw [pow_succ]
      nlinarith
  have h := hgen (j.val - i.val) i (by omega)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin grid.len) = j := Fin.ext (by simp only; omega)
  rwa [heq] at h

/-- Grid index range `[class(l), class(h)]` of one support. -/
noncomputable def classifySupportRange (grid : DoublingGrid) (support : ℝ × ℝ) : Comp (ℕ × ℕ) :=
  Comp.bind (classifyStoredGrid grid 0 grid.len support.1) fun i =>
  Comp.bind (classifyStoredGrid grid 0 grid.len support.2) fun j =>
    Comp.emitN .arrayWrite 2 (i, j)

theorem classifySupportRange_cost (grid : DoublingGrid) (support : ℝ × ℝ) :
    (classifySupportRange grid support).cost ≤ 64 * (Nat.clog 2 (grid.len + 2) + 1) + 34 := by
  have h1 := classifyStoredGrid_cost grid 0 grid.len support.1
  have h2 := classifyStoredGrid_cost grid 0 grid.len support.2
  simp only [classifySupportRange, Comp.bind_cost', Comp.emitN_cost, Nat.sub_zero] at h1 h2 ⊢
  omega

/-- Per-name grid ranges (absent for names without a support). -/
noncomputable def readNameRange {k : ℕ} (grid : DoublingGrid) (lo names : Fin k → Option ℝ)
    (idx : Fin k) : Comp (Option (ℕ × ℕ)) :=
  Comp.bind (Comp.emit .arrayRead (lo idx)) fun l =>
  Comp.bind (Comp.emit .arrayRead (names idx)) fun a =>
  Comp.bind (Comp.emit .branch (l, a)) fun la =>
    match la with
    | (some l, some a) =>
      Comp.bind (scaleByOuterF D cert 3 a) fun h =>
      Comp.bind (classifySupportRange grid (l, h)) fun r => Comp.pure (some r)
    | _ => Comp.pure none

theorem readNameRange_cost {k : ℕ} (grid : DoublingGrid) (lo names : Fin k → Option ℝ) (idx : Fin k) :
    (readNameRange D cert grid lo names idx).cost ≤
      100*(3 * outerFExp D cert + 10 * (Nat.clog 2 (grid.len + 2) + 1) + 5) := by
  unfold readNameRange
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  rcases lo idx with _ | l <;> rcases names idx with _ | a
  all_goals simp only [Comp.pure_cost, Comp.bind_cost']
  all_goals try omega
  have := classifySupportRange_cost grid (l, (scaleByOuterF D cert 3 a).val)
  have hs := scaleByOuterF_cost_le_large D cert 3 a (by omega)
  omega

theorem readNameRange_val {k : ℕ} (grid : DoublingGrid) (lo names : Fin k → Option ℝ) (idx : Fin k)
    (l a : ℝ) (hl : lo idx = some l) (ha : names idx = some a) :
    (readNameRange D cert grid lo names idx).val =
      some ((classifyStoredGrid grid 0 grid.len l).val,
        (classifyStoredGrid grid 0 grid.len (outerF D cert ^ 3 * a)).val) := by
  unfold readNameRange
  simp only [Comp.bind_val', Comp.emit_val, hl, ha, scaleByOuterF_val, classifySupportRange,
    Comp.emitN_val, Comp.pure_val]

/-- Cutoff of one block: the grid floor of its scale inside its name's range when aligned, the
scale itself otherwise. -/
noncomputable def readOuterCutoff {nb k : ℕ} (grid : DoublingGrid) (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (ranges : Fin k → Option (ℕ × ℕ))
    (B : Fin nb) : Comp ℝ :=
  Comp.bind (Comp.emit .arrayRead (scale B)) fun s =>
  Comp.bind (Comp.emit .arrayRead (outerAlignedName aligned entry B)) fun name =>
  Comp.bind (Comp.emit .branch name) fun name =>
    match name with
    | none => Comp.emit .realCopy s
    | some idx =>
      Comp.bind (Comp.emit .arrayRead (ranges idx)) fun range =>
      Comp.bind (Comp.emit .branch range) fun range =>
        match range with
        | none => Comp.emit .realCopy s
        | some (i, j) =>
          Comp.bind (classifyStoredGrid grid i j s) fun c =>
            if hc : c < grid.len then Comp.emit .arrayRead (grid.base ⟨c, hc⟩)
            else Comp.emit .realCopy s

theorem readOuterCutoff_cost {nb k : ℕ} (grid : DoublingGrid) (aligned : Fin nb → Bool)
    (entry : Fin nb → Option (Fin k × ℝ)) (scale : Fin nb → ℝ) (ranges : Fin k → Option (ℕ × ℕ))
    (width : ℕ) (hw : ∀ idx i j, ranges idx = some (i, j) → j - i ≤ width) (B : Fin nb) :
    (readOuterCutoff grid aligned entry scale ranges B).cost ≤ 32 * (Nat.clog 2 (width + 2) + 1) + 22 := by
  unfold readOuterCutoff
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  rcases outerAlignedName aligned entry B with _ | idx
  · simp only [Comp.emit_cost]; omega
  · simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    cases hr : ranges idx with
    | none => simp only [Comp.emit_cost]; omega
    | some r =>
      rcases r with ⟨i, j⟩
      simp only [Comp.bind_cost']
      have h1 := classifyStoredGrid_cost grid i j (scale B)
      have h2 : Nat.clog 2 (j - i + 2) ≤ Nat.clog 2 (width + 2) :=
        Nat.clog_mono_right 2 (by have := hw idx i j hr; omega)
      split_ifs <;> simp only [Comp.emit_cost] <;> omega

end SSSP.Outer
