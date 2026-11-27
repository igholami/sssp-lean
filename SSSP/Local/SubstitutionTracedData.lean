import SSSP.Local.CapTracedData
import SSSP.Primitives.ArrayScatter

/-!
# Traced Arrays for Substituting Atoms (Lemma 5.15)

Traced passes used by `substituteAtoms` (`SSSP/Local/Substitution.lean`):

* `initTableTraced`, `filterMapTraced`, `flatMapTraced`: allocation and list scans with one
  recorded operation per entry read or written;
* `scatterArray_provenance`: every entry of a scattered table is initial or a written value;
* `buildSigmaPacking`: prefix offsets of consecutive blocks and a stored owner table, giving the
  dense numbering `(Σ i, Fin (sz i)) ≃ Fin total` read from those tables (`SigmaPacking.equiv`).
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives

/-! ## Generic traced scans -/

/-- Allocate a table of `n` entries, one write per entry. -/
def initTableTraced {α : Type} (n : ℕ) (v : α) : Comp (Fin n → α) :=
  Comp.emitN .arrayWrite n (fun _ => v)

@[simp] theorem initTableTraced_val {α : Type} (n : ℕ) (v : α) :
    (initTableTraced n v).val = fun _ => v := rfl

@[simp] theorem initTableTraced_cost {α : Type} (n : ℕ) (v : α) :
    (initTableTraced n v).cost = n := by simp [initTableTraced]

/-- Keep the present images of a partial map, one read and at most one write per entry. -/
def filterMapTraced {α β : Type} (f : α → Option β) : List α → Comp (List β)
  | [] => Comp.pure []
  | a :: rest =>
    Comp.bind (filterMapTraced f rest) fun acc =>
      Comp.bind (Comp.emit .arrayRead (f a)) fun b =>
        match b with
        | some y => Comp.emit .arrayWrite (y :: acc)
        | none => Comp.pure acc

@[simp] theorem filterMapTraced_val {α β : Type} (f : α → Option β) (l : List α) :
    (filterMapTraced f l).val = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [filterMapTraced, Comp.bind_val', Comp.emit_val]
    cases h : f a <;> simp [h, ih, List.filterMap_cons]

theorem filterMapTraced_cost {α β : Type} (f : α → Option β) (l : List α) :
    (filterMapTraced f l).cost ≤ 2 * l.length := by
  induction l with
  | nil => simp [filterMapTraced]
  | cons a rest ih =>
    cases h : f a <;> simp [filterMapTraced, h, Comp.bind_cost'] <;> omega

/-- Concatenate the images of every entry: `k` reads per input entry and one write per output
entry. -/
def flatMapTraced {α β : Type} (k : ℕ) (f : α → List β) : List α → Comp (List β)
  | [] => Comp.pure []
  | a :: rest =>
    Comp.bind (flatMapTraced k f rest) fun acc =>
      Comp.bind (Comp.emitN .arrayRead k (f a)) fun ys =>
        Comp.emitN .arrayWrite ys.length (ys ++ acc)

@[simp] theorem flatMapTraced_val {α β : Type} (k : ℕ) (f : α → List β) (l : List α) :
    (flatMapTraced k f l).val = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [flatMapTraced, ih, List.flatMap_cons]

theorem flatMapTraced_cost {α β : Type} (k : ℕ) (f : α → List β) (l : List α) :
    (flatMapTraced k f l).cost = k * l.length + (l.flatMap f).length := by
  induction l with
  | nil => simp [flatMapTraced]
  | cons a rest ih =>
    simp only [flatMapTraced, Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val, ih,
      List.length_cons, List.flatMap_cons, List.length_append]
    ring

/-- Every entry of a scattered table is the initial entry or the value of a scattered item. -/
theorem scatterArray_provenance {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β)
    (xs : List α) (out : Fin n → β) (i : Fin n) :
    (scatterArray key value xs out).val i = out i ∨
      ∃ x ∈ xs, key x = i ∧ (scatterArray key value xs out).val i = value x := by
  induction xs generalizing out with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    simp only [scatterArray, Comp.bind_val', Comp.emit_val]
    rcases ih (Function.update out (key x) (value x)) with h | ⟨y, hy, hk, hv⟩
    · rw [h]
      by_cases hi : i = key x
      · subst hi
        exact Or.inr ⟨x, List.mem_cons_self .., rfl, by rw [Function.update_self]⟩
      · exact Or.inl (Function.update_of_ne hi _ _)
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hk, hv⟩

/-! ## Block offsets -/

/-- Prefix sum of the block sizes before block `i`. -/
def offsetSpec {m : ℕ} (sz : Fin m → ℕ) (i : Fin m) : ℕ :=
  (((List.finRange m).map sz).take i.val).sum

/-- Total size of all blocks. -/
def totalSpec {m : ℕ} (sz : Fin m → ℕ) : ℕ := ((List.finRange m).map sz).sum

theorem sum_take_mono (l : List ℕ) {a b : ℕ} (h : a ≤ b) : (l.take a).sum ≤ (l.take b).sum := by
  have h1 : l.take b = (l.take b).take a ++ (l.take b).drop a := (List.take_append_drop _ _).symm
  have h2 : (l.take b).take a = l.take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [h1, h2, List.sum_append]
  omega

theorem offsetSpec_succ {m : ℕ} (sz : Fin m → ℕ) (i : Fin m) :
    (((List.finRange m).map sz).take (i.val + 1)).sum = offsetSpec sz i + sz i := by
  unfold offsetSpec
  have hi : i.val < ((List.finRange m).map sz).length := by simp
  rw [List.sum_take_succ _ _ hi]
  simp

theorem offsetSpec_add_le {m : ℕ} (sz : Fin m → ℕ) {i j : Fin m} (h : i < j) :
    offsetSpec sz i + sz i ≤ offsetSpec sz j := by
  rw [← offsetSpec_succ]
  exact sum_take_mono _ (by exact h)

theorem offsetSpec_add_le_total {m : ℕ} (sz : Fin m → ℕ) (i : Fin m) :
    offsetSpec sz i + sz i ≤ totalSpec sz := by
  rw [← offsetSpec_succ]
  unfold totalSpec
  conv_rhs => rw [← List.take_length (l := (List.finRange m).map sz)]
  exact sum_take_mono _ (by simp)

theorem exists_block_of_lt_total {m : ℕ} (sz : Fin m → ℕ) (t : ℕ) (ht : t < totalSpec sz) :
    ∃ i : Fin m, offsetSpec sz i ≤ t ∧ t < offsetSpec sz i + sz i := by
  classical
  let L := (List.finRange m).map sz
  have hL : L.length = m := by simp [L]
  have hex : ∃ k, t < (L.take (k + 1)).sum := ⟨m, by
    have : L.take (m + 1) = L := List.take_of_length_le (by omega)
    rw [this]; exact ht⟩
  let k := Nat.find hex
  have hk : t < (L.take (k + 1)).sum := Nat.find_spec hex
  have hkm : k < m := by
    by_contra hge
    push Not at hge
    have hmk : (L.take (k + 1)).sum = L.sum := by rw [List.take_of_length_le (by omega)]
    have hmin := Nat.find_min hex (show m - 1 < k by
      have : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp [totalSpec] at ht
        · exact h0
      omega)
    apply hmin
    have : L.take (m - 1 + 1) = L := List.take_of_length_le (by omega)
    rw [this]; exact ht
  refine ⟨⟨k, hkm⟩, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · change (L.take k).sum ≤ t
      rw [h0]; simp
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      change (L.take k).sum ≤ t
      have : k - 1 + 1 = k := by omega
      rw [this] at hmin; exact hmin
  · rw [← offsetSpec_succ]; exact hk

/-- Offsets of every block from one pass over the blocks in order. -/
def offsetLoop {m : ℕ} (sz : Fin m → ℕ) :
    List (Fin m) → ℕ → (Fin m → ℕ) → Comp ((Fin m → ℕ) × ℕ)
  | [], acc, t => Comp.pure (t, acc)
  | i :: rest, acc, t =>
    Comp.bind (Comp.emit .arrayRead (sz i)) fun s =>
      Comp.bind (Comp.emit .arrayWrite (Function.update t i acc)) fun t' =>
        Comp.bind (Comp.emit .wordAdd (acc + s)) fun acc' => offsetLoop sz rest acc' t'

theorem offsetLoop_cost {m : ℕ} (sz : Fin m → ℕ) (l : List (Fin m)) (acc : ℕ) (t : Fin m → ℕ) :
    (offsetLoop sz l acc t).cost = 3 * l.length := by
  induction l generalizing acc t with
  | nil => rfl
  | cons i rest ih =>
    simp only [offsetLoop, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

theorem offsetLoop_total {m : ℕ} (sz : Fin m → ℕ) (l : List (Fin m)) (acc : ℕ) (t : Fin m → ℕ) :
    (offsetLoop sz l acc t).val.2 = acc + (l.map sz).sum := by
  induction l generalizing acc t with
  | nil => simp [offsetLoop]
  | cons i rest ih =>
    simp only [offsetLoop, Comp.bind_val', Comp.emit_val, ih, List.map_cons, List.sum_cons]
    omega

theorem offsetLoop_entry {m : ℕ} (sz : Fin m → ℕ) (l : List (Fin m)) (hl : l.Nodup)
    (acc : ℕ) (t : Fin m → ℕ) (i : Fin m) :
    (offsetLoop sz l acc t).val.1 i =
      if i ∈ l then acc + ((l.take (l.idxOf i)).map sz).sum else t i := by
  induction l generalizing acc t with
  | nil => simp [offsetLoop]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp hl
    simp only [offsetLoop, Comp.bind_val', Comp.emit_val]
    rw [ih hrest]
    by_cases hij : i = j
    · subst hij
      simp [hj, List.idxOf_cons_self]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hir : i ∈ rest
      · simp only [hir, ↓reduceIte, List.mem_cons, hij, false_or, List.idxOf_cons_ne _ hji,
          List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      · simp [hir, hij, Function.update_of_ne hij]

theorem finRange_idxOf {m : ℕ} (i : Fin m) : (List.finRange m).idxOf i = i.val := by
  have hnd := List.nodup_finRange m
  have hi : i.val < (List.finRange m).length := by simp
  have h := hnd.idxOf_getElem i.val hi
  simp only [List.getElem_finRange] at h
  simpa using h

/-! ## Sigma packing -/

/-- Stored offsets and owner table of consecutive blocks with sizes `sz`. -/
structure SigmaPacking {m : ℕ} (sz : Fin m → ℕ) where
  offset : Fin m → ℕ
  total : ℕ
  owner : Fin total → Option (Fin m)
  offset_eq : ∀ i, offset i = offsetSpec sz i
  total_eq : total = totalSpec sz
  owner_eq : ∀ (i : Fin m) (x : Fin (sz i)) (h : offset i + x.val < total),
    owner ⟨offset i + x.val, h⟩ = some i

namespace SigmaPacking

variable {m : ℕ} {sz : Fin m → ℕ} (P : SigmaPacking sz)

theorem key_lt (s : Σ i : Fin m, Fin (sz i)) : P.offset s.1 + s.2.val < P.total := by
  rw [P.offset_eq, P.total_eq]
  have := offsetSpec_add_le_total sz s.1
  have := s.2.isLt
  omega

/-- Dense identifier of an element of a block. -/
def key (s : Σ i : Fin m, Fin (sz i)) : Fin P.total := ⟨P.offset s.1 + s.2.val, P.key_lt s⟩

theorem key_surj (t : Fin P.total) : ∃ s, P.key s = t := by
  have ht : t.val < totalSpec sz := P.total_eq ▸ t.isLt
  obtain ⟨i, h1, h2⟩ := exists_block_of_lt_total sz t.val ht
  rw [← P.offset_eq] at h1 h2
  refine ⟨⟨i, ⟨t.val - P.offset i, by omega⟩⟩, Fin.ext ?_⟩
  simp only [key]
  omega

theorem owner_key (s : Σ i : Fin m, Fin (sz i)) : P.owner (P.key s) = some s.1 :=
  P.owner_eq s.1 s.2 (P.key_lt s)

theorem owner_isSome (t : Fin P.total) : (P.owner t).isSome := by
  obtain ⟨s, rfl⟩ := P.key_surj t
  rw [P.owner_key]; rfl

theorem owner_block (t : Fin P.total) :
    P.offset ((P.owner t).get (P.owner_isSome t)) ≤ t.val ∧
      t.val < P.offset ((P.owner t).get (P.owner_isSome t)) +
        sz ((P.owner t).get (P.owner_isSome t)) := by
  obtain ⟨s, rfl⟩ := P.key_surj t
  have h : (P.owner (P.key s)).get (P.owner_isSome (P.key s)) = s.1 := by
    simp only [P.owner_key, Option.get_some]
  rw [h]
  simp only [key]
  have := s.2.isLt
  omega

/-- Dense numbering of all block elements, read from the stored offsets and owners. -/
def equiv : (Σ i : Fin m, Fin (sz i)) ≃ Fin P.total where
  toFun := P.key
  invFun t :=
    ⟨(P.owner t).get (P.owner_isSome t),
      ⟨t.val - P.offset ((P.owner t).get (P.owner_isSome t)), by have := P.owner_block t; omega⟩⟩
  left_inv s := by
    have h : (P.owner (P.key s)).get (P.owner_isSome (P.key s)) = s.1 := by
      simp only [P.owner_key, Option.get_some]
    rcases s with ⟨i, x⟩
    simp only at h
    simp only
    generalize_proofs h1 h2
    revert h2
    rw [h]
    intro h2
    congr 1
    apply Fin.ext
    simp [key]
  right_inv t := by
    apply Fin.ext
    simp only [key]
    have := P.owner_block t
    omega

end SigmaPacking

/-- All block elements in block order. -/
def sigmaList {m : ℕ} (sz : Fin m → ℕ) : List (Σ i : Fin m, Fin (sz i)) :=
  (List.finRange m).flatMap fun i => (List.finRange (sz i)).map fun x => ⟨i, x⟩

theorem sigmaList_length {m : ℕ} (sz : Fin m → ℕ) : (sigmaList sz).length = totalSpec sz := by
  unfold sigmaList totalSpec
  rw [List.length_flatMap]
  simp

theorem mem_sigmaList {m : ℕ} (sz : Fin m → ℕ) (s : Σ i : Fin m, Fin (sz i)) : s ∈ sigmaList sz := by
  unfold sigmaList
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨s.1, s.2, rfl⟩

theorem sigmaList_nodup {m : ℕ} (sz : Fin m → ℕ) : (sigmaList sz).Nodup := by
  unfold sigmaList
  refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange _).map (fun a b h => by
    simpa using h), ?_⟩
  refine (List.nodup_finRange m).pairwise_of_forall_ne fun i _ j _ hij => ?_
  rw [Function.onFun, List.disjoint_left]
  intro s hs ht
  simp only [List.mem_map, List.mem_finRange, true_and] at hs ht
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, hy⟩ := ht
  exact hij (congrArg Sigma.fst hy).symm

/-- Offsets (one pass), the explicit element list (one write per element), and the owner
table (scatter). -/
noncomputable def buildSigmaPacking {m : ℕ} (sz : Fin m → ℕ) : Comp (SigmaPacking sz) := by
  classical
  let offRun := offsetLoop sz (List.finRange m) 0 (fun _ => 0)
  let offset : Fin m → ℕ := offRun.val.1
  let total : ℕ := offRun.val.2
  have hoff : ∀ i, offset i = offsetSpec sz i := fun i => by
    change (offsetLoop sz (List.finRange m) 0 (fun _ => 0)).val.1 i = _
    rw [offsetLoop_entry sz _ (List.nodup_finRange m), if_pos (List.mem_finRange i), finRange_idxOf,
      offsetSpec, ← List.map_take, Nat.zero_add]
  have htot : total = totalSpec sz := by
    change (offsetLoop sz (List.finRange m) 0 (fun _ => 0)).val.2 = _
    rw [offsetLoop_total, Nat.zero_add]; rfl
  have hkey : ∀ s : Σ i : Fin m, Fin (sz i), offset s.1 + s.2.val < total := fun s => by
    rw [hoff, htot]
    have := offsetSpec_add_le_total sz s.1
    have := s.2.isLt
    omega
  let listRun := flatMapTraced 1 (fun i => (List.finRange (sz i)).map fun x => (⟨i, x⟩ : Σ i, Fin (sz i)))
    (List.finRange m)
  let initRun := initTableTraced total (none : Option (Fin m))
  let keyF : (Σ i : Fin m, Fin (sz i)) → Fin total := fun s => ⟨offset s.1 + s.2.val, hkey s⟩
  have hkeyInj : Function.Injective keyF := by
    intro s t h
    have hv : offset s.1 + s.2.val = offset t.1 + t.2.val := congrArg Fin.val h
    rw [hoff, hoff] at hv
    have hst : s.1 = t.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := offsetSpec_add_le sz hlt; have := s.2.isLt; omega
      · have := offsetSpec_add_le sz hlt; have := t.2.isLt; omega
    rcases s with ⟨i, x⟩
    rcases t with ⟨j, y⟩
    simp only at hst hv
    subst hst
    have : x = y := Fin.ext (by omega)
    subst this; rfl
  let ownerRun := scatterArray keyF (fun s => some s.1) listRun.val initRun.val
  have howner : ∀ (i : Fin m) (x : Fin (sz i)) (h : offset i + x.val < total),
      ownerRun.val ⟨offset i + x.val, h⟩ = some i := by
    intro i x h
    have hl : listRun.val = sigmaList sz := by
      change (flatMapTraced 1 _ (List.finRange m)).val = _
      rw [flatMapTraced_val]; rfl
    have hm := scatterArray_member keyF (fun s => some s.1) listRun.val initRun.val
      (hl ▸ sigmaList_nodup sz) hkeyInj ⟨i, x⟩ (hl ▸ mem_sigmaList sz _)
    exact hm
  exact
    { val :=
        { offset := offset
          total := total
          owner := ownerRun.val
          offset_eq := hoff
          total_eq := htot
          owner_eq := howner }
      trace := offRun.trace ++ listRun.trace ++ initRun.trace ++ ownerRun.trace }

theorem buildSigmaPacking_cost {m : ℕ} (sz : Fin m → ℕ) :
    (buildSigmaPacking sz).cost ≤ 4 * m + 5 * totalSpec sz := by
  have h3 : ∀ {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β) (xs : List α)
      (out : Fin n → β), (scatterArray key value xs out).trace.length = 3 * xs.length :=
    fun key value xs out => scatterArray_cost key value xs out
  have h1 := offsetLoop_cost sz (List.finRange m) 0 (fun _ => 0)
  have h2 := flatMapTraced_cost 1 (fun i => (List.finRange (sz i)).map fun x =>
    (⟨i, x⟩ : Σ i, Fin (sz i))) (List.finRange m)
  have hfl : ((List.finRange m).flatMap fun i => (List.finRange (sz i)).map fun x =>
      (⟨i, x⟩ : Σ i, Fin (sz i))).length = totalSpec sz := sigmaList_length sz
  have htot := offsetLoop_total sz (List.finRange m) 0 (fun _ => 0)
  unfold buildSigmaPacking
  simp only [Comp.cost, List.length_append, h3, flatMapTraced_val, hfl, initTableTraced, Comp.emitN,
    List.length_replicate, htot]
  simp only [Comp.cost, List.length_finRange, hfl] at h1 h2
  unfold totalSpec at *
  omega

/-! ## Parts as blocks -/

/-- Block size of a part: an atom contributes `size p`, a singleton one entry. -/
def partBlockSize {n : ℕ} (isAtom : Fin n → Bool) (size : (p : Fin n) → isAtom p = true → ℕ)
    (p : Fin n) : ℕ :=
  if hp : isAtom p = true then size p hp else 1

/-- Singleton parts and atom-local entries as consecutive blocks over the parts. -/
def partSigmaEquiv {n : ℕ} (isAtom : Fin n → Bool) (size : (p : Fin n) → isAtom p = true → ℕ) :
    ({p : Fin n // isAtom p = false} ⊕ Σ p : {p : Fin n // isAtom p = true}, Fin (size p.1 p.2)) ≃
      Σ p : Fin n, Fin (partBlockSize isAtom size p) where
  toFun
    | Sum.inl sp => ⟨sp.1, ⟨0, by
        have : ¬ isAtom sp.1 = true := by simp [sp.2]
        simp [partBlockSize, this]⟩⟩
    | Sum.inr ⟨ap, x⟩ => ⟨ap.1, ⟨x.val, by
        have h := x.isLt
        simp only [partBlockSize, dif_pos ap.2]; exact h⟩⟩
  invFun s :=
    if hp : isAtom s.1 = true then
      Sum.inr ⟨⟨s.1, hp⟩, ⟨s.2.val, by
        have h := s.2.isLt
        simp only [partBlockSize, dif_pos hp] at h; exact h⟩⟩
    else Sum.inl ⟨s.1, by simpa using hp⟩
  left_inv := by
    rintro (sp | ⟨ap, x⟩)
    · have : ¬ isAtom sp.1 = true := by simp [sp.2]
      simp [this]
    · simp [ap.2]
  right_inv := by
    rintro ⟨p, x⟩
    by_cases hp : isAtom p = true
    · simp [hp]
    · have hx : x.val = 0 := by
        have h := x.isLt
        simp only [partBlockSize, hp] at h
        simp at h; omega
      simp only [hp, Bool.false_eq_true, dite_false]
      congr 1
      exact Fin.ext hx.symm

end SSSP.Local

namespace SSSP.Local

theorem list_sum_map_le_two_mul {α : Type} (f g : α → ℕ) (h : ∀ a, f a ≤ 2 * g a) (l : List α) :
    (l.map f).sum ≤ 2 * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem totalSpec_le_two_mul {m : ℕ} (f g : Fin m → ℕ) (h : ∀ i, f i ≤ 2 * g i) :
    totalSpec f ≤ 2 * totalSpec g := list_sum_map_le_two_mul f g h _

end SSSP.Local
