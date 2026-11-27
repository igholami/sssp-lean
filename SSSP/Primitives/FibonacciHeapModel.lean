import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph

/-!
# Minimum Spanning Trees (Section 3.2: Lemmas 3.3, 3.4, and 3.5)

Formalizes:
1. **Fibonacci Heap amortized analysis (Lemma 3.3 / `lem:heap-bound`)**:
   Forest structure with attachment-ordered children, mark bits, degrees, keys,
   potential `Φ = numRoots + 2 * numMarked`, the Fibonacci subtree-size lower
   bound `Nat.fib (d + 2) ≤ size`, logarithmic degree bound `d < 3 + 2 * clog 2 (s + 1)`,
   `O(1)` amortized `insert` and `decreaseKey` (cascading cuts),
   `O(1 + log(s + 1))` amortized `extractMin` (degree-array consolidation),
   and non-increasing potential on discard.
2. **Bounded Prim Growth Pass (Algorithm 1 & Lemma 3.4 / `lem:growth-pass`)**:
   Strict total edge order `(G.w e, e.val)`, canonical minimum spanning tree and
   cut property, quotient graph contraction, component bound `≤ 1 + 2 * l' / B`
   via disjoint-growth boundary-edge double charging, and pass cost
   `O(l' + k' * (1 + log(min(k', B) + 1)))`.
3. **Three-Pass MST Algorithm and Bottleneck Property (Lemma 3.5 / `lem:mst`)**:
   `SpanningTree G`, unique tree paths `treePath`, tree path lengths `D_T`,
   tree bottlenecks `b_T`, three passes with `B₁ = max 2 (clog 2 (L k))`,
   `B₂ = L k`, `B₃ = none`, exact MST correctness, bottleneck optimality
   `b_T T x y ≤ p.maxEdge`, and `O(m + n * tau n)` deterministic operation count.
-/

set_option autoImplicit false

namespace SSSP.Primitives

open SSSP.Model

@[simp] private theorem comp_map_val {α β : Type} (f : α → β) (c : Comp α) :
    (Comp.map f c).val = f c.val := rfl

@[simp] private theorem comp_map_cost {α β : Type} (f : α → β) (c : Comp α) :
    (Comp.map f c).cost = c.cost := rfl

/-! ## Section 1: Edge Keys and Fibonacci Heap Amortized Analysis (Lemma 3.3) -/

/-- Comparison comparator bundled with its `Comp` implementation and unit cost bound. -/
structure KeyCmp (κ : Type) [LinearOrder κ] where
  leM : κ → κ → Comp Bool
  leM_val : ∀ a b, (leM a b).val = true ↔ a ≤ b
  costBound : ℕ
  leM_cost : ∀ a b, (leM a b).cost ≤ costBound

/-- Edge comparison key `(weight, index)` breaking real-weight ties by edge index. -/
structure EdgeKey where
  weight : ℝ
  idx : ℕ

noncomputable instance : LinearOrder EdgeKey where
  le a b := a.weight < b.weight ∨ (a.weight = b.weight ∧ a.idx ≤ b.idx)
  lt a b := a.weight < b.weight ∨ (a.weight = b.weight ∧ a.idx < b.idx)
  le_refl a := Or.inr ⟨rfl, le_refl _⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, le_of_lt h2⟩
      · rintro (h3 | ⟨h3, h4⟩)
        · rcases h with h1 | ⟨h1, _⟩ <;> linarith
        · rcases h with h1 | ⟨_, h2⟩
          · linarith
          · omega
    · rintro ⟨h1 | ⟨h1, h2⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, ?_⟩
        by_contra hge
        exact hnot (Or.inr ⟨h1.symm, by omega⟩)
  le_antisymm a b hab hba := by
    cases a with | mk wa ia =>
    cases b with | mk wb ib =>
    simp only at hab hba
    have hw : wa = wb := by
      rcases hab with h1 | ⟨h1, _⟩ <;> rcases hba with h2 | ⟨h2, _⟩ <;> linarith
    have hi : ia = ib := by
      rcases hab with h1 | ⟨_, h2⟩
      · linarith
      · rcases hba with h3 | ⟨_, h4⟩
        · linarith
        · omega
    subst hw; subst hi; rfl
  le_total a b := by
    rcases lt_trichotomy a.weight b.weight with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.idx b.idx with hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

/-- Unit-cost comparison of `EdgeKey` values in the comparison--addition model. -/
noncomputable def edgeKeyLeM (a b : EdgeKey) : Comp Bool :=
  Comp.bind (Comp.realLt a.weight b.weight) fun isLt =>
    if isLt then Comp.pure true
    else
      Comp.bind (Comp.realLe a.weight b.weight) fun isLe =>
        if isLe then Comp.emit .wordCmp (decide (a.idx ≤ b.idx))
        else Comp.pure false

theorem edgeKeyLeM_val (a b : EdgeKey) : (edgeKeyLeM a b).val = true ↔ a ≤ b := by
  unfold edgeKeyLeM Comp.realLt Comp.realLe Comp.emit
  simp only [Comp.bind_val']
  by_cases hlt : a.weight < b.weight
  · simp only [decide_eq_true hlt, ↓reduceIte, Comp.pure_val, true_iff]
    exact Or.inl hlt
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Comp.bind_val']
    by_cases hle : a.weight ≤ b.weight
    · have heq : a.weight = b.weight := le_antisymm hle (le_of_not_gt hlt)
      simp only [decide_eq_true hle, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hi; exact Or.inr ⟨heq, hi⟩
      · rintro (h | ⟨_, hi⟩)
        · exact absurd h hlt
        · exact hi
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, Comp.pure_val,
        Bool.false_eq_true, false_iff]
      rintro (h | ⟨h, _⟩)
      · exact hlt h
      · exact hle (le_of_eq h)

theorem edgeKeyLeM_cost (a b : EdgeKey) : (edgeKeyLeM a b).cost ≤ 3 := by
  unfold edgeKeyLeM
  simp only [Comp.bind_cost', Comp.realLt_cost]
  split_ifs
  · simp
  · simp only [Comp.bind_cost', Comp.realLe_cost]
    split_ifs <;> simp

noncomputable def edgeKeyCmp : KeyCmp EdgeKey where
  leM := edgeKeyLeM
  leM_val := edgeKeyLeM_val
  costBound := 3
  leM_cost := edgeKeyLeM_cost

/-! ### Fibonacci Heap Trees -/

/-- A node in a Fibonacci heap forest. Children are stored in reverse attachment
order (newest child at the head, oldest child at the tail). -/
inductive FibTree (κ α : Type) where
  | node (key : κ) (val : α) (marked : Bool) (children : List (FibTree κ α))

namespace FibTree

variable {κ α : Type}

def key : FibTree κ α → κ | .node k _ _ _ => k
def val : FibTree κ α → α | .node _ v _ _ => v
def marked : FibTree κ α → Bool | .node _ _ m _ => m
def children : FibTree κ α → List (FibTree κ α) | .node _ _ _ cs => cs
def degree (t : FibTree κ α) : ℕ := t.children.length

def setMarked (m : Bool) : FibTree κ α → FibTree κ α
  | .node k v _ cs => .node k v m cs

def setKey (k' : κ) : FibTree κ α → FibTree κ α
  | .node _ v m cs => .node k' v m cs

@[simp] theorem key_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).key = t.key := by
  cases t; rfl
@[simp] theorem val_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).val = t.val := by
  cases t; rfl
@[simp] theorem marked_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).marked = m := by
  cases t; rfl
@[simp] theorem children_setMarked (m : Bool) (t : FibTree κ α) :
    (t.setMarked m).children = t.children := by cases t; rfl
@[simp] theorem degree_setMarked (m : Bool) (t : FibTree κ α) :
    (t.setMarked m).degree = t.degree := by cases t; rfl

mutual
  def size : FibTree κ α → ℕ
    | .node _ _ _ cs => 1 + sizeList cs
  def sizeList : List (FibTree κ α) → ℕ
    | [] => 0
    | c :: cs => c.size + sizeList cs
end

mutual
  /-- Number of marked nodes in a tree (counting all nodes with `marked = true`). -/
  def numMarked : FibTree κ α → ℕ
    | .node _ _ m cs => (if m then 1 else 0) + numMarkedList cs
  def numMarkedList : List (FibTree κ α) → ℕ
    | [] => 0
    | c :: cs => c.numMarked + numMarkedList cs
end

mutual
  def entries : FibTree κ α → List (κ × α)
    | .node k v _ cs => (k, v) :: entriesList cs
  def entriesList : List (FibTree κ α) → List (κ × α)
    | [] => []
    | c :: cs => c.entries ++ entriesList cs
end

/- Structural Fibonacci degree invariant: for each surviving child `c` with `k` older
siblings, `c.degree ≥ k` when `c` is unmarked and `c.degree ≥ k - 1` when `c` is marked. -/
mutual
  def Valid : FibTree κ α → Prop
    | .node _ _ _ cs => ValidChildren cs
  def ValidChildren : List (FibTree κ α) → Prop
    | [] => True
    | c :: cs =>
      c.Valid ∧
      (if c.marked then cs.length - 1 ≤ c.degree else cs.length ≤ c.degree) ∧
      ValidChildren cs
end

/- Min-heap ordering invariant: each parent's key is `≤` every child's key. -/
mutual
  def HeapOrdered [LinearOrder κ] : FibTree κ α → Prop
    | .node k _ _ cs => HeapOrderedChildren k cs
  def HeapOrderedChildren [LinearOrder κ] (pk : κ) : List (FibTree κ α) → Prop
    | [] => True
    | c :: cs => pk ≤ c.key ∧ c.HeapOrdered ∧ HeapOrderedChildren pk cs
end

theorem size_pos (t : FibTree κ α) : 1 ≤ t.size := by
  cases t; simp [size]

@[simp] theorem sizeList_append (xs ys : List (FibTree κ α)) :
    sizeList (xs ++ ys) = sizeList xs + sizeList ys := by
  induction xs with
  | nil => simp [sizeList]
  | cons x xs ih => simp [sizeList, ih, Nat.add_assoc]

@[simp] theorem numMarkedList_append (xs ys : List (FibTree κ α)) :
    numMarkedList (xs ++ ys) = numMarkedList xs + numMarkedList ys := by
  induction xs with
  | nil => simp [numMarkedList]
  | cons x xs ih => simp [numMarkedList, ih, Nat.add_assoc]

@[simp] theorem entriesList_append (xs ys : List (FibTree κ α)) :
    entriesList (xs ++ ys) = entriesList xs ++ entriesList ys := by
  induction xs with
  | nil => simp [entriesList]
  | cons x xs ih => simp [entriesList, ih, List.append_assoc]

mutual
  theorem entries_length : ∀ (t : FibTree κ α), t.entries.length = t.size
    | .node _ _ _ cs => by
      simp [entries, size, entriesList_length cs, Nat.add_comm]
  theorem entriesList_length : ∀ (cs : List (FibTree κ α)), (entriesList cs).length = sizeList cs
    | [] => rfl
    | c :: cs => by
      simp [entriesList, sizeList, entries_length c, entriesList_length cs]
end

theorem numMarked_setMarked_false (t : FibTree κ α) :
    (t.setMarked false).numMarked + (if t.marked then 1 else 0) = t.numMarked := by
  cases t with
  | node k v m cs =>
    cases m <;> simp [setMarked, numMarked, marked] <;> omega

theorem numMarked_setMarked_false_le (t : FibTree κ α) :
    (t.setMarked false).numMarked ≤ t.numMarked := by
  have := numMarked_setMarked_false t; omega

theorem valid_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).Valid ↔ t.Valid := by
  cases t; simp [setMarked, Valid]

theorem heapOrdered_setMarked [LinearOrder κ] (m : Bool) (t : FibTree κ α) :
    (t.setMarked m).HeapOrdered ↔ t.HeapOrdered := by
  cases t; simp [setMarked, HeapOrdered]

theorem size_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).size = t.size := by
  cases t; rfl

theorem entries_setMarked (m : Bool) (t : FibTree κ α) : (t.setMarked m).entries = t.entries := by
  cases t; rfl

mutual
  theorem key_le_of_mem_entries [LinearOrder κ] :
      ∀ (t : FibTree κ α), t.HeapOrdered → ∀ p ∈ t.entries, t.key ≤ p.1
    | .node k _ _ cs, ho, p, hp => by
      simp only [entries, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact le_refl k
      · exact key_le_of_mem_entriesList k cs ho p hp
  theorem key_le_of_mem_entriesList [LinearOrder κ] :
      ∀ (pk : κ) (cs : List (FibTree κ α)), HeapOrderedChildren pk cs →
        ∀ p ∈ entriesList cs, pk ≤ p.1
    | _, [], _, _, hp => by simp [entriesList] at hp
    | pk, c :: rest, ⟨hkle, hco, hro⟩, p, hp => by
      simp only [entriesList, List.mem_append] at hp
      rcases hp with hpc | hpr
      · exact le_trans hkle (key_le_of_mem_entries c hco p hpc)
      · exact key_le_of_mem_entriesList pk rest hro p hpr
end

/-! #### Fibonacci Subtree-Size Lower Bound and Logarithmic Degree Bound (Lemma 3.3) -/

mutual
  theorem fib_le_size : ∀ (t : FibTree κ α), t.Valid → Nat.fib (t.degree + 2) ≤ t.size
    | .node _ _ _ cs, hv => fib_le_sizeList cs hv
  theorem fib_le_sizeList : ∀ (cs : List (FibTree κ α)), ValidChildren cs →
      Nat.fib (cs.length + 2) ≤ 1 + sizeList cs
    | [], _ => by simp [sizeList, Nat.fib]
    | c :: rest, ⟨hcv, hdeg, hrest⟩ => by
      have hdeg' : rest.length - 1 ≤ c.degree := by
        split_ifs at hdeg <;> omega
      have hcsize : Nat.fib (c.degree + 2) ≤ c.size := fib_le_size c hcv
      have hrsize : Nat.fib (rest.length + 2) ≤ 1 + sizeList rest := fib_le_sizeList rest hrest
      simp only [List.length_cons, sizeList]
      cases hlen : rest.length with
      | zero =>
        have h1 : 1 ≤ c.size := c.size_pos
        simp [Nat.fib]; omega
      | succ k =>
        have hdk : k + 2 ≤ c.degree + 2 := by omega
        have hfib1 : Nat.fib (k + 2) ≤ c.size := le_trans (Nat.fib_mono hdk) hcsize
        have hfib2 : Nat.fib (k + 3) ≤ 1 + sizeList rest := by simpa [hlen] using hrsize
        have hrec : Nat.fib (k + 1 + 1 + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
          rw [show k + 1 + 1 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two]
        omega
end

theorem fib_ge_two_pow (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have hstep : 2 * Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 4) := by
      have h1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
        rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
      have h2 : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 3) := Nat.fib_mono (by omega)
      omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have heq : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [heq]
    omega

/-- Explicit logarithmic degree bound matching Lemma 3.3:
every valid node in a heap of size `s` has degree strictly less than
`3 + 2 * Nat.clog 2 (s + 1)`. -/
theorem degree_lt_bound (t : FibTree κ α) (hv : t.Valid) {s : ℕ} (hs : t.size ≤ s) :
    t.degree < 3 + 2 * Nat.clog 2 (s + 1) := by
  have hfib : Nat.fib (t.degree + 2) ≤ s := le_trans (fib_le_size t hv) hs
  have hpow : 2 ^ (t.degree / 2) ≤ s := by
    calc 2 ^ (t.degree / 2) ≤ Nat.fib (2 * (t.degree / 2) + 2) := fib_ge_two_pow _
      _ ≤ Nat.fib (t.degree + 2) := Nat.fib_mono (by omega)
      _ ≤ s := hfib
  have hlt : 2 ^ (t.degree / 2) < s + 1 := by omega
  have hclog : t.degree / 2 < Nat.clog 2 (s + 1) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
  omega

/-- Linking two unmarked trees of equal degree by making the larger-keyed root
an unmarked child of the smaller-keyed root. -/
def link [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) : Comp (FibTree κ α) :=
  Comp.bind (cmp.leM t₁.key t₂.key) fun le =>
    if le then
      Comp.emit .arrayWrite (.node t₁.key t₁.val false (t₂.setMarked false :: t₁.children))
    else
      Comp.emit .arrayWrite (.node t₂.key t₂.val false (t₁.setMarked false :: t₂.children))

theorem link_cost [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) :
    (link cmp t₁ t₂).cost ≤ cmp.costBound + 1 := by
  unfold link
  simp only [Comp.bind_cost']
  have hc := cmp.leM_cost t₁.key t₂.key
  split_ifs <;> simp <;> omega

theorem link_valid [LinearOrder κ] (cmp : KeyCmp κ) {t₁ t₂ : FibTree κ α}
    (hv₁ : t₁.Valid) (hv₂ : t₂.Valid) (hdeg : t₁.degree = t₂.degree) :
    (link cmp t₁ t₂).val.Valid := by
  unfold link
  simp only [Comp.bind_val']
  split_ifs
  · cases t₁ with | node k₁ v₁ m₁ cs₁ =>
    simp only [Comp.emit_val, Valid, ValidChildren, marked_setMarked, Bool.false_eq_true, ↓reduceIte,
      degree_setMarked, valid_setMarked]
    exact ⟨hv₂, by simpa [degree] using hdeg.le, hv₁⟩
  · cases t₂ with | node k₂ v₂ m₂ cs₂ =>
    simp only [Comp.emit_val, Valid, ValidChildren, marked_setMarked, Bool.false_eq_true, ↓reduceIte,
      degree_setMarked, valid_setMarked]
    exact ⟨hv₁, by simpa [degree] using hdeg.ge, hv₂⟩

theorem link_heapOrdered [LinearOrder κ] (cmp : KeyCmp κ) {t₁ t₂ : FibTree κ α}
    (ho₁ : t₁.HeapOrdered) (ho₂ : t₂.HeapOrdered) :
    (link cmp t₁ t₂).val.HeapOrdered := by
  unfold link
  simp only [Comp.bind_val']
  split_ifs with hle
  · have hle' : t₁.key ≤ t₂.key := (cmp.leM_val _ _).mp hle
    cases t₁ with | node k₁ v₁ m₁ cs₁ =>
    simp only [Comp.emit_val, HeapOrdered, HeapOrderedChildren, key_setMarked, heapOrdered_setMarked]
    exact ⟨hle', ho₂, ho₁⟩
  · have hgt' : t₂.key ≤ t₁.key := le_of_not_ge fun h => hle ((cmp.leM_val _ _).mpr h)
    cases t₂ with | node k₂ v₂ m₂ cs₂ =>
    simp only [Comp.emit_val, HeapOrdered, HeapOrderedChildren, key_setMarked, heapOrdered_setMarked]
    exact ⟨hgt', ho₁, ho₂⟩

theorem link_marked [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) :
    (link cmp t₁ t₂).val.marked = false := by
  unfold link; simp only [Comp.bind_val']; split_ifs <;> rfl

theorem link_degree [LinearOrder κ] (cmp : KeyCmp κ) {t₁ t₂ : FibTree κ α}
    (hdeg : t₁.degree = t₂.degree) :
    (link cmp t₁ t₂).val.degree = t₁.degree + 1 := by
  unfold link; simp only [Comp.bind_val']
  split_ifs
  · simp [degree, children]
  · change t₂.children.length + 1 = t₁.degree + 1
    change t₁.degree = t₂.children.length at hdeg
    omega

theorem link_size [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) :
    (link cmp t₁ t₂).val.size = t₁.size + t₂.size := by
  unfold link; simp only [Comp.bind_val']
  split_ifs
  · cases t₁; simp [size, sizeList, size_setMarked, children]; omega
  · cases t₂; simp [size, sizeList, size_setMarked, children]; omega

theorem link_numMarked_le [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) :
    (link cmp t₁ t₂).val.numMarked ≤ t₁.numMarked + t₂.numMarked := by
  unfold link; simp only [Comp.bind_val']
  split_ifs
  · cases t₁ with | node _ _ m₁ cs₁ =>
    have h2 := numMarked_setMarked_false_le t₂
    simp only [Comp.emit_val, numMarked, numMarkedList, children, Bool.false_eq_true, ↓reduceIte, zero_add]
    cases m₁ <;> simp <;> omega
  · cases t₂ with | node _ _ m₂ cs₂ =>
    have h1 := numMarked_setMarked_false_le t₁
    simp only [Comp.emit_val, numMarked, numMarkedList, children, Bool.false_eq_true, ↓reduceIte, zero_add]
    cases m₂ <;> simp <;> omega

theorem link_entries_perm [LinearOrder κ] (cmp : KeyCmp κ) (t₁ t₂ : FibTree κ α) :
    (link cmp t₁ t₂).val.entries.Perm (t₁.entries ++ t₂.entries) := by
  unfold link; simp only [Comp.bind_val']
  split_ifs
  · cases t₁ with | node k₁ v₁ m₁ cs₁ =>
    simp only [Comp.emit_val, entries, entriesList, entries_setMarked, List.cons_append]
    exact List.Perm.cons (k₁, v₁) List.perm_append_comm
  · cases t₂ with | node k₂ v₂ m₂ cs₂ =>
    simp only [Comp.emit_val, entries, entriesList, entries_setMarked]
    have h1 : ((k₂, v₂) :: (t₁.entries ++ entriesList cs₂)).Perm
        (t₁.entries ++ (k₂, v₂) :: entriesList cs₂) := by
      simpa using (List.perm_middle (a := (k₂, v₂)) (l₁ := t₁.entries) (l₂ := entriesList cs₂)).symm
    exact h1

/-! ### Zipper and Cascading Cuts -/

/-- A single parent frame along the path from a focused node up to its tree root. -/
structure ParentFrame (κ α : Type) where
  pKey : κ
  pVal : α
  pMarked : Bool
  younger : List (FibTree κ α)
  older : List (FibTree κ α)

/-- Plug a subtree back into its parent frames to recover the root tree. -/
def plug (t : FibTree κ α) : List (ParentFrame κ α) → FibTree κ α
  | [] => t
  | f :: fs => plug (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) fs

theorem validChildren_remove {younger older : List (FibTree κ α)} {t : FibTree κ α}
    (hv : ValidChildren (younger ++ t :: older)) :
    ValidChildren (younger ++ older) := by
  induction younger with
  | nil => exact hv.2.2
  | cons c ys ih =>
    rcases hv with ⟨hcv, hdeg, hrest⟩
    refine ⟨hcv, ?_, ih hrest⟩
    have hlen : (ys ++ older).length ≤ (ys ++ t :: older).length := by simp
    change (if c.marked then (ys ++ t :: older).length - 1 ≤ c.degree
      else (ys ++ t :: older).length ≤ c.degree) at hdeg
    change (if c.marked then (ys ++ older).length - 1 ≤ c.degree
      else (ys ++ older).length ≤ c.degree)
    split_ifs at hdeg ⊢ <;> omega

theorem validChildren_replace_same {younger older : List (FibTree κ α)} {t t' : FibTree κ α}
    (hv : ValidChildren (younger ++ t :: older))
    (hv' : t'.Valid) (hdeg : t'.degree = t.degree) (hmark : t'.marked = t.marked) :
    ValidChildren (younger ++ t' :: older) := by
  induction younger with
  | nil =>
    rcases hv with ⟨_, hd, hrest⟩
    refine ⟨hv', ?_, hrest⟩
    rw [hmark, hdeg]; exact hd
  | cons c ys ih =>
    rcases hv with ⟨hcv, hd, hrest⟩
    refine ⟨hcv, ?_, ih hrest⟩
    simpa [List.length_append] using hd

theorem validChildren_replace_mark {younger older : List (FibTree κ α)} {t t' : FibTree κ α}
    (hv : ValidChildren (younger ++ t :: older))
    (hv' : t'.Valid) (hwas : t.marked = false) (hnow : t'.marked = true)
    (hdeg : t.degree - 1 ≤ t'.degree) :
    ValidChildren (younger ++ t' :: older) := by
  induction younger with
  | nil =>
    rcases hv with ⟨_, hd, hrest⟩
    simp only [hwas, Bool.false_eq_true, ↓reduceIte] at hd
    refine ⟨hv', ?_, hrest⟩
    simp only [hnow, ↓reduceIte]
    omega
  | cons c ys ih =>
    rcases hv with ⟨hcv, hd, hrest⟩
    refine ⟨hcv, ?_, ih hrest⟩
    simpa [List.length_append] using hd

theorem heapOrderedChildren_remove [LinearOrder κ] {pk : κ}
    {younger older : List (FibTree κ α)} {t : FibTree κ α}
    (ho : HeapOrderedChildren pk (younger ++ t :: older)) :
    HeapOrderedChildren pk (younger ++ older) := by
  induction younger with
  | nil => exact ho.2.2
  | cons c ys ih => exact ⟨ho.1, ho.2.1, ih ho.2.2⟩

theorem heapOrderedChildren_replace [LinearOrder κ] {pk : κ}
    {younger older : List (FibTree κ α)} {t t' : FibTree κ α}
    (ho : HeapOrderedChildren pk (younger ++ t :: older))
    (hkey : pk ≤ t'.key) (ho' : t'.HeapOrdered) :
    HeapOrderedChildren pk (younger ++ t' :: older) := by
  induction younger with
  | nil => exact ⟨hkey, ho', ho.2.2⟩
  | cons c ys ih => exact ⟨ho.1, ho.2.1, ih ho.2.2⟩

theorem valid_of_plug {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    (hv : (plug t fs).Valid) : t.Valid := by
  induction fs generalizing t with
  | nil => exact hv
  | cons f fs ih =>
    have hparent : ValidChildren (f.younger ++ t :: f.older) := ih hv
    generalize f.younger = ys at hparent
    induction ys with
    | nil => exact hparent.1
    | cons c ys ihy => exact ihy hparent.2.2

theorem heapOrdered_of_plug [LinearOrder κ] {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    (ho : (plug t fs).HeapOrdered) : t.HeapOrdered := by
  induction fs generalizing t with
  | nil => exact ho
  | cons f fs ih =>
    have hparent : HeapOrderedChildren f.pKey (f.younger ++ t :: f.older) := ih ho
    generalize f.younger = ys at hparent
    induction ys with
    | nil => exact hparent.2.1
    | cons c ys ihy => exact ihy hparent.2.2

theorem plug_marked_eq {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    (hfs : fs ≠ []) :
    ∀ t', (plug t' fs).marked = (plug t fs).marked := by
  induction fs generalizing t with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    intro t'
    cases fs with
    | nil => rfl
    | cons g gs => exact ih (List.cons_ne_nil g gs) _

theorem plug_replace_valid {t t' : FibTree κ α} {fs : List (ParentFrame κ α)}
    (hv : (plug t fs).Valid) (hv' : t'.Valid)
    (hdeg : t'.degree = t.degree) (hmark : t'.marked = t.marked) :
    (plug t' fs).Valid := by
  induction fs generalizing t t' with
  | nil => exact hv'
  | cons f fs ih =>
    simp only [plug] at hv ⊢
    have hnode : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
      valid_of_plug hv
    have hnode' : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t' :: f.older)) :=
      validChildren_replace_same hnode hv' hdeg hmark
    exact ih hv hnode' (by simp [degree, children]) rfl

theorem plug_replace_mark_valid {t t' : FibTree κ α} {fs : List (ParentFrame κ α)}
    (hv : (plug t fs).Valid) (hv' : t'.Valid)
    (hwas : t.marked = false) (hnow : t'.marked = true)
    (hdeg : t.degree - 1 ≤ t'.degree) :
    (plug t' fs).Valid := by
  cases fs with
  | nil => exact hv'
  | cons f fs =>
    simp only [plug] at hv ⊢
    have hnode : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
      valid_of_plug hv
    have hnode' : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t' :: f.older)) :=
      validChildren_replace_mark hnode hv' hwas hnow hdeg
    exact plug_replace_valid hv hnode' (by simp [degree, children]) rfl

theorem plug_replace_heapOrdered [LinearOrder κ] {t t' : FibTree κ α}
    {fs : List (ParentFrame κ α)}
    (ho : (plug t fs).HeapOrdered) (ho' : t'.HeapOrdered)
    (hle : t'.key ≤ t.key) (hpar : ∀ f fs', fs = f :: fs' → f.pKey ≤ t'.key) :
    (plug t' fs).HeapOrdered := by
  induction fs generalizing t t' with
  | nil => exact ho'
  | cons f fs ih =>
    simp only [plug] at ho ⊢
    have hnode : HeapOrdered (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
      heapOrdered_of_plug ho
    have hpk : f.pKey ≤ t'.key := hpar f fs rfl
    have hnode' : HeapOrdered (.node f.pKey f.pVal f.pMarked (f.younger ++ t' :: f.older)) :=
      heapOrderedChildren_replace hnode hpk ho'
    exact ih ho hnode' (le_refl f.pKey) (fun g gs hgs => by
      subst hgs
      simp only [plug] at ho
      have hg : HeapOrderedChildren g.pKey
          (g.younger ++ (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :: g.older) :=
        heapOrdered_of_plug ho
      generalize g.younger = ys at hg
      induction ys with
      | nil => exact hg.1
      | cons c ys ihy => exact ihy hg.2.2)

theorem plug_size (t : FibTree κ α) (fs : List (ParentFrame κ α)) :
    (plug t fs).size = t.size + fs.foldr (fun f acc => 1 + sizeList f.younger + sizeList f.older + acc) 0 := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    simp only [plug, ih, size, sizeList_append, sizeList, List.foldr_cons]
    omega

theorem plug_numMarked (t : FibTree κ α) (fs : List (ParentFrame κ α)) :
    (plug t fs).numMarked = t.numMarked +
      fs.foldr (fun f acc => (if f.pMarked then 1 else 0) +
        numMarkedList f.younger + numMarkedList f.older + acc) 0 := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    simp only [plug, ih, numMarked, numMarkedList_append, numMarkedList, List.foldr_cons]
    omega

theorem plug_entries_perm (t : FibTree κ α) (fs : List (ParentFrame κ α)) :
    (plug t fs).entries.Perm (t.entries ++
      fs.flatMap (fun f => (f.pKey, f.pVal) :: (entriesList f.younger ++ entriesList f.older))) := by
  induction fs generalizing t with
  | nil => simp [plug]
  | cons f fs ih =>
    simp only [plug, List.flatMap_cons]
    refine (ih _).trans ?_
    simp only [entries, entriesList_append, entriesList, List.cons_append]
    have h1 : ((f.pKey, f.pVal) :: (entriesList f.younger ++ (t.entries ++ entriesList f.older))).Perm
        (t.entries ++ ((f.pKey, f.pVal) :: (entriesList f.younger ++ entriesList f.older))) := by
      have ha : (entriesList f.younger ++ (t.entries ++ entriesList f.older)).Perm
          (t.entries ++ (entriesList f.younger ++ entriesList f.older)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      exact (List.Perm.cons _ ha).trans (List.perm_middle.symm)
    simpa only [List.cons_append, List.append_assoc] using List.Perm.append_right _ h1

/-- Cascading cut along parent frames `fs` after cutting a child out of the bottom frame.
Every newly cut nonroot is unmarked and prepended to `roots`. -/
def cascade (fs : List (ParentFrame κ α)) (roots : List (FibTree κ α)) :
    Comp (List (FibTree κ α)) :=
  match fs with
  | [] => Comp.pure roots
  | [f] =>
    -- Root loses a child; roots always remain unmarked.
    Comp.emitN .arrayWrite 2
      ((.node f.pKey f.pVal false (f.younger ++ f.older)) :: roots)
  | f :: g :: rest =>
    if f.pMarked then
      -- Second child loss: cut `f` to root list (unmarked) and cascade upward.
      Comp.bind (Comp.emitN .arrayWrite 3 ()) fun _ =>
        cascade (g :: rest) ((.node f.pKey f.pVal false (f.younger ++ f.older)) :: roots)
    else
      -- First child loss on a nonroot: mark `f` and stop.
      Comp.emitN .arrayWrite 2
        (plug (.node f.pKey f.pVal true (f.younger ++ f.older)) (g :: rest) :: roots)

theorem cascade_valid {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)}
    (hv_plug : (plug t fs).Valid)
    (hroot_unmarked : (plug t fs).marked = false)
    (hv_roots : ∀ r ∈ roots, r.Valid ∧ r.marked = false) :
    ∀ r ∈ (cascade fs roots).val, r.Valid ∧ r.marked = false := by
  induction fs generalizing t roots with
  | nil => exact hv_roots
  | cons f fs ih =>
    cases fs with
    | nil =>
      intro r hr
      simp only [cascade, Comp.emitN_val, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨validChildren_remove hv_plug, rfl⟩
      · exact hv_roots r hr
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        have hfnode : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
          valid_of_plug hv_plug
        have hcut : Valid (.node f.pKey f.pVal false (f.younger ++ f.older)) :=
          validChildren_remove hfnode
        apply ih (t := .node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older))
          hv_plug hroot_unmarked
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨hcut, rfl⟩
        · exact hv_roots r hr
      · intro r hr
        simp only [Comp.emitN_val, List.mem_cons] at hr
        rcases hr with rfl | hr
        · have hfnode : Valid (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
            valid_of_plug hv_plug
          have hcut : Valid (.node f.pKey f.pVal true (f.younger ++ f.older)) :=
            validChildren_remove hfnode
          have hplug' : (plug (.node f.pKey f.pVal true (f.younger ++ f.older)) (g :: rest)).Valid :=
            plug_replace_mark_valid (t := .node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older))
              hv_plug hcut (Bool.eq_false_iff.mpr hpm) rfl
              (by simp [degree, children, List.length_append])
          exact ⟨hplug', by
            rw [plug_marked_eq (t := .node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older))
              (List.cons_ne_nil g rest)]
            exact hroot_unmarked⟩
        · exact hv_roots r hr

theorem plug_key_eq_of_cons {t t' : FibTree κ α} {fs : List (ParentFrame κ α)}
    (hfs : fs ≠ []) : (plug t' fs).key = (plug t fs).key := by
  induction fs generalizing t t' with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g gs => exact ih (List.cons_ne_nil g gs)

theorem plug_key_le_node [LinearOrder κ] {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    (ho : (plug t fs).HeapOrdered) : (plug t fs).key ≤ t.key := by
  have hmem : (t.key, t.val) ∈ (plug t fs).entries := by
    apply (plug_entries_perm t fs).mem_iff.mpr
    apply List.mem_append_left
    cases t; simp [entries, key, val]
  exact key_le_of_mem_entries (plug t fs) ho (t.key, t.val) hmem

theorem cascade_heapOrdered [LinearOrder κ] {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)}
    (ho_plug : (plug t fs).HeapOrdered)
    (ho_roots : ∀ r ∈ roots, r.HeapOrdered) :
    ∀ r ∈ (cascade fs roots).val, r.HeapOrdered := by
  induction fs generalizing t roots with
  | nil => exact ho_roots
  | cons f fs ih =>
    cases fs with
    | nil =>
      intro r hr
      simp only [cascade, Comp.emitN_val, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact heapOrderedChildren_remove ho_plug
      · exact ho_roots r hr
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        have hfnode : HeapOrdered (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
          heapOrdered_of_plug ho_plug
        have hcut : HeapOrdered (.node f.pKey f.pVal false (f.younger ++ f.older)) :=
          heapOrderedChildren_remove hfnode
        apply ih (t := .node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) ho_plug
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hcut
        · exact ho_roots r hr
      · intro r hr
        simp only [Comp.emitN_val, List.mem_cons] at hr
        rcases hr with rfl | hr
        · have hfnode : HeapOrdered (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :=
            heapOrdered_of_plug ho_plug
          have hcut : HeapOrdered (.node f.pKey f.pVal true (f.younger ++ f.older)) :=
            heapOrderedChildren_remove hfnode
          have hgnode : HeapOrdered (.node g.pKey g.pVal g.pMarked
              (g.younger ++ (.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) :: g.older)) :=
            heapOrdered_of_plug ho_plug
          have hgpk : g.pKey ≤ f.pKey := by
            generalize g.younger = ys at hgnode
            induction ys with
            | nil => exact hgnode.1
            | cons c ys ihy => exact ihy hgnode.2.2
          exact plug_replace_heapOrdered
            (t := .node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older))
            ho_plug hcut (le_refl f.pKey) (fun g' gs' hgs => by
              cases hgs; exact hgpk)
        · exact ho_roots r hr

theorem cascade_head_key [LinearOrder κ] {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)} (hfs : fs ≠ [])
    (ho_plug : (plug t fs).HeapOrdered)
    (hge_roots : ∀ r ∈ roots, (plug t fs).key ≤ r.key) :
    ∃ h rest, (cascade fs roots).val = h :: rest ∧ h.key = (plug t fs).key ∧
      ∀ r ∈ rest, (plug t fs).key ≤ r.key := by
  induction fs generalizing t roots with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    cases fs with
    | nil =>
      refine ⟨.node f.pKey f.pVal false (f.younger ++ f.older), roots, rfl, rfl, hge_roots⟩
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        have hfk : (plug tf (g :: rest)).key ≤ f.pKey := plug_key_le_node ho_plug
        apply ih (t := tf) (List.cons_ne_nil g rest) ho_plug
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hfk
        · exact hge_roots r hr
      · refine ⟨plug (.node f.pKey f.pVal true (f.younger ++ f.older)) (g :: rest),
          roots, rfl, ?_, hge_roots⟩
        exact plug_key_eq_of_cons (List.cons_ne_nil g rest)

theorem cascade_size {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)} (hfs : fs ≠ []) :
    sizeList (cascade fs roots).val + t.size = (plug t fs).size + sizeList roots := by
  induction fs generalizing t roots with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [cascade, plug, size, sizeList, sizeList_append]; omega
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        have hih := ih (t := tf) (roots := (.node f.pKey f.pVal false (f.younger ++ f.older)) :: roots)
          (List.cons_ne_nil g rest)
        simp only [sizeList, tf, size, sizeList_append] at hih
        change sizeList (cascade (g :: rest)
          (node f.pKey f.pVal false (f.younger ++ f.older) :: roots)).val + t.size =
          (plug (node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)) (g :: rest)).size +
            sizeList roots
        omega
      · simp only [Comp.emitN_val, sizeList, plug_size, size, sizeList_append, List.foldr_cons]
        omega

theorem cascade_entries_perm {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)} (hfs : fs ≠ []) :
    (t.entries ++ entriesList (cascade fs roots).val).Perm
      ((plug t fs).entries ++ entriesList roots) := by
  induction fs generalizing t roots with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp only [cascade, Comp.emitN_val, entriesList, plug, entries, entriesList_append]
      have h1 : (t.entries ++ (f.pKey, f.pVal) :: (entriesList f.younger ++ entriesList f.older)).Perm
          ((f.pKey, f.pVal) :: (entriesList f.younger ++ (t.entries ++ entriesList f.older))) := by
        have ha : (t.entries ++ (entriesList f.younger ++ entriesList f.older)).Perm
            (entriesList f.younger ++ (t.entries ++ entriesList f.older)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        exact List.perm_middle.trans (List.Perm.cons _ ha)
      simpa only [List.append_assoc] using List.Perm.append_right (entriesList roots) h1
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        let cutf := FibTree.node f.pKey f.pVal false (f.younger ++ f.older)
        have hih := ih (t := tf) (roots := cutf :: roots) (List.cons_ne_nil g rest)
        have htf : tf.entries.Perm (t.entries ++ cutf.entries) := by
          simp only [tf, cutf, entries, entriesList_append, entriesList]
          have ha : (entriesList f.younger ++ (t.entries ++ entriesList f.older)).Perm
              (t.entries ++ (entriesList f.younger ++ entriesList f.older)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact (List.Perm.cons _ ha).trans (List.perm_middle.symm)
        have h1 : (cutf.entries ++ (t.entries ++ entriesList (cascade (g :: rest) (cutf :: roots)).val)).Perm
            (cutf.entries ++ ((plug tf (g :: rest)).entries ++ entriesList roots)) := by
          have s1 : (cutf.entries ++ (t.entries ++ entriesList (cascade (g :: rest) (cutf :: roots)).val)).Perm
              ((t.entries ++ cutf.entries) ++ entriesList (cascade (g :: rest) (cutf :: roots)).val) := by
            rw [← List.append_assoc]; exact List.Perm.append_right _ List.perm_append_comm
          have s2 := s1.trans (List.Perm.append_right _ htf.symm)
          have s3 := s2.trans hih
          have s4 : ((plug tf (g :: rest)).entries ++ entriesList (cutf :: roots)).Perm
              (cutf.entries ++ ((plug tf (g :: rest)).entries ++ entriesList roots)) := by
            simp only [entriesList, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact s3.trans s4
        exact (List.perm_append_left_iff _).mp h1
      · simp only [cascade, Comp.emitN_val, entriesList]
        let cutf := FibTree.node f.pKey f.pVal true (f.younger ++ f.older)
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        have htf : (t.entries ++ cutf.entries).Perm tf.entries := by
          simp only [tf, cutf, entries, entriesList_append, entriesList]
          have ha : (t.entries ++ (entriesList f.younger ++ entriesList f.older)).Perm
              (entriesList f.younger ++ (t.entries ++ entriesList f.older)) := by
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          exact List.perm_middle.trans (List.Perm.cons _ ha)
        have hp1 := plug_entries_perm cutf (g :: rest)
        have hp2 := plug_entries_perm tf (g :: rest)
        have hplug : (t.entries ++ (plug cutf (g :: rest)).entries).Perm (plug tf (g :: rest)).entries := by
          have s1 := List.Perm.append_left t.entries hp1
          rw [← List.append_assoc] at s1
          exact (s1.trans (List.Perm.append_right _ htf)).trans hp2.symm
        rw [← List.append_assoc]
        exact List.Perm.append_right _ hplug

/-- Potential of a forest of Fibonacci trees: `numRoots + 2 * numMarked`. -/
def listPot (rs : List (FibTree κ α)) : ℕ := rs.length + 2 * numMarkedList rs

/-- Amortized cost bound for `cascade` with any potential weight `c ≥ 3`:
each cascading cut removes a mark (-2 to potential) and creates a root (+1 to potential),
paying for its 3 primitive operations and leaving an `O(1)` additive constant. -/
theorem cascade_amortized {t : FibTree κ α} {fs : List (ParentFrame κ α)}
    {roots : List (FibTree κ α)} (hfs : fs ≠ []) (c : ℕ) (hc : 3 ≤ c) :
    (cascade fs roots).cost + c * listPot (cascade fs roots).val + 2 * c * t.numMarked ≤
      c * ((1 + roots.length) + 2 * ((plug t fs).numMarked + numMarkedList roots)) + (2 * c + 2) := by
  induction fs generalizing t roots with
  | nil => exact absurd rfl hfs
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp only [cascade, Comp.emitN_cost, Comp.emitN_val, listPot, List.length_cons,
        numMarkedList, plug, numMarked, numMarkedList_append, Bool.false_eq_true, ↓reduceIte, zero_add]
      cases f.pMarked <;> simp <;> nlinarith
    | cons g rest =>
      simp only [cascade]
      split_ifs with hpm
      · simp only [Comp.bind_cost', Comp.emitN_cost, Comp.bind_val']
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        let cutf := FibTree.node f.pKey f.pVal false (f.younger ++ f.older)
        have hih := ih (t := tf) (roots := cutf :: roots) (List.cons_ne_nil g rest)
        have htf_m : tf.numMarked = 1 + t.numMarked + cutf.numMarked := by
          simp only [tf, cutf, numMarked, hpm, ↓reduceIte, Bool.false_eq_true, zero_add,
            numMarkedList_append, numMarkedList]
          omega
        simp only [List.length_cons, numMarkedList] at hih
        rw [htf_m] at hih
        change 3 + (cascade (g :: rest) (cutf :: roots)).cost +
            c * listPot (cascade (g :: rest) (cutf :: roots)).val + 2 * c * t.numMarked ≤
            c * (1 + roots.length + 2 * ((plug tf (g :: rest)).numMarked + numMarkedList roots)) + (2 * c + 2)
        nlinarith
      · simp only [Comp.emitN_cost, Comp.emitN_val, listPot, List.length_cons, numMarkedList,
          plug_numMarked, numMarked, hpm, Bool.false_eq_true, ↓reduceIte, zero_add,
          numMarkedList_append, List.foldr_cons]
        nlinarith

/-! ### Finding a Node Zipper in a Forest (Handle Lookup) -/

/- Pure structural lookup for the zipper to a node with value `v` inside a tree.
In the RAM implementation this is an `O(1)` handle-array read `pos[v]`. -/
mutual
  def findInTree [DecidableEq α] (v : α) : FibTree κ α → Option (FibTree κ α × List (ParentFrame κ α))
    | t@(.node k w m cs) =>
      if w = v then some (t, [])
      else findInChildren v k w m [] cs
  def findInChildren [DecidableEq α] (v : α) (pk : κ) (pw : α) (pm : Bool)
      (acc : List (FibTree κ α)) :
      List (FibTree κ α) → Option (FibTree κ α × List (ParentFrame κ α))
    | [] => none
    | c :: rest =>
      match findInTree v c with
      | some (focus, fs) => some (focus, fs ++ [⟨pk, pw, pm, acc.reverse, rest⟩])
      | none => findInChildren v pk pw pm (c :: acc) rest
end

theorem plug_append (t : FibTree κ α) (fs₁ fs₂ : List (ParentFrame κ α)) :
    plug t (fs₁ ++ fs₂) = plug (plug t fs₁) fs₂ := by
  induction fs₁ generalizing t with
  | nil => rfl
  | cons f fs ih => simp [plug, ih]

mutual
  theorem findInTree_spec [DecidableEq α] (v : α) :
      ∀ (t : FibTree κ α) focus fs, findInTree v t = some (focus, fs) →
        focus.val = v ∧ plug focus fs = t
    | .node k w m cs, focus, fs, h => by
      unfold findInTree at h
      split_ifs at h with hwv
      · cases h; exact ⟨hwv, rfl⟩
      · exact findInChildren_spec v k w m [] cs focus fs h
  theorem findInChildren_spec [DecidableEq α] (v : α) (pk : κ) (pw : α) (pm : Bool)
      (acc : List (FibTree κ α)) :
      ∀ (cs : List (FibTree κ α)) focus fs,
        findInChildren v pk pw pm acc cs = some (focus, fs) →
        focus.val = v ∧ plug focus fs = .node pk pw pm (acc.reverse ++ cs)
    | [], _, _, h => by simp [findInChildren] at h
    | c :: rest, focus, fs, h => by
      unfold findInChildren at h
      cases hfc : findInTree v c with
      | some p =>
        rw [hfc] at h; cases h
        obtain ⟨hv, hplug⟩ := findInTree_spec v c p.1 p.2 hfc
        refine ⟨hv, ?_⟩
        rw [plug_append, hplug]
        rfl
      | none =>
        rw [hfc] at h
        have ih := findInChildren_spec v pk pw pm (c :: acc) rest focus fs h
        simpa [List.reverse_cons, List.append_assoc] using ih
end

mutual
  theorem findInTree_some_of_mem [DecidableEq α] (v : α) :
      ∀ (t : FibTree κ α), (∃ k, (k, v) ∈ t.entries) → (findInTree v t).isSome
    | .node k w m cs, hmem => by
      unfold findInTree
      split_ifs with hwv
      · rfl
      · rcases hmem with ⟨k', hk'⟩
        simp only [entries, List.mem_cons] at hk'
        rcases hk' with heq | hcs
        · cases heq; exact absurd rfl hwv
        · exact findInChildren_some_of_mem v k w m [] cs ⟨k', hcs⟩
  theorem findInChildren_some_of_mem [DecidableEq α] (v : α) (pk : κ) (pw : α) (pm : Bool)
      (acc : List (FibTree κ α)) :
      ∀ (cs : List (FibTree κ α)), (∃ k, (k, v) ∈ entriesList cs) →
        (findInChildren v pk pw pm acc cs).isSome
    | [], hmem => by rcases hmem with ⟨_, h⟩; simp [entriesList] at h
    | c :: rest, hmem => by
      unfold findInChildren
      cases hfc : findInTree v c with
      | some p => rfl
      | none =>
        rcases hmem with ⟨k', hk'⟩
        simp only [entriesList, List.mem_append] at hk'
        rcases hk' with hc | hr
        · have hs := findInTree_some_of_mem v c ⟨k', hc⟩
          rw [hfc] at hs; simp at hs
        · exact findInChildren_some_of_mem v pk pw pm (c :: acc) rest ⟨k', hr⟩
end

def findInList [DecidableEq α] (v : α) :
    List (FibTree κ α) → Option (FibTree κ α × List (ParentFrame κ α) × List (FibTree κ α))
  | [] => none
  | r :: rs =>
    match findInTree v r with
    | some (focus, fs) => some (focus, fs, rs)
    | none =>
      match findInList v rs with
      | some (focus, fs, other) => some (focus, fs, r :: other)
      | none => none

theorem findInList_spec [DecidableEq α] (v : α) (rs : List (FibTree κ α)) :
    ∀ focus fs other, findInList v rs = some (focus, fs, other) →
      focus.val = v ∧ (plug focus fs :: other).Perm rs := by
  induction rs with
  | nil => intro _ _ _ h; simp [findInList] at h
  | cons r rs ih =>
    intro focus fs other h
    unfold findInList at h
    cases hfr : findInTree v r with
    | some p =>
      rw [hfr] at h; cases h
      obtain ⟨hv, hplug⟩ := findInTree_spec v r p.1 p.2 hfr
      exact ⟨hv, by rw [hplug]⟩
    | none =>
      rw [hfr] at h
      cases hfl : findInList v rs with
      | some q =>
        rw [hfl] at h; cases h
        obtain ⟨hv, hperm⟩ := ih q.1 q.2.1 q.2.2 hfl
        exact ⟨hv, (List.Perm.swap r (plug q.1 q.2.1) q.2.2).trans (List.Perm.cons r hperm)⟩
      | none => rw [hfl] at h; cases h

theorem findInList_some_of_mem [DecidableEq α] (v : α) (rs : List (FibTree κ α))
    (hmem : ∃ k, (k, v) ∈ entriesList rs) :
    (findInList v rs).isSome := by
  induction rs with
  | nil => rcases hmem with ⟨_, h⟩; simp [entriesList] at h
  | cons r rs ih =>
    unfold findInList
    cases hfr : findInTree v r with
    | some p => rfl
    | none =>
      rcases hmem with ⟨k', hk'⟩
      simp only [entriesList, List.mem_append] at hk'
      rcases hk' with hr | hrs
      · have hs := findInTree_some_of_mem v r ⟨k', hr⟩
        rw [hfr] at hs; simp at hs
      · have hs := ih ⟨k', hrs⟩
        cases hfl : findInList v rs <;> simp_all

end FibTree

/-! ### Fibonacci Heap Forest and Amortized Operations (Lemma 3.3) -/

/-- A Fibonacci heap represented as a forest of unmarked heap-ordered valid
Fibonacci trees, with the minimum-key root maintained at the head of `roots`. -/
structure FibHeap (κ α : Type) where
  roots : List (FibTree κ α)

namespace FibHeap

variable {κ α : Type}

def empty : FibHeap κ α := ⟨[]⟩
def isEmpty (H : FibHeap κ α) : Bool := H.roots.isEmpty
def numRoots (H : FibHeap κ α) : ℕ := H.roots.length
def size (H : FibHeap κ α) : ℕ := FibTree.sizeList H.roots
def numMarked (H : FibHeap κ α) : ℕ := FibTree.numMarkedList H.roots
def entries (H : FibHeap κ α) : List (κ × α) := FibTree.entriesList H.roots

/-- Potential function `Φ(H) = numRoots(H) + 2 * numMarked(H)`. -/
def potential (H : FibHeap κ α) : ℕ := H.numRoots + 2 * H.numMarked

def MinAtHead [LinearOrder κ] (rs : List (FibTree κ α)) : Prop :=
  match rs with
  | [] => True
  | r :: rest => ∀ r' ∈ rest, r.key ≤ r'.key

/-- Full Fibonacci heap structural, heap-order, unmarked-root, and min-pointer invariant. -/
structure Valid [LinearOrder κ] (H : FibHeap κ α) : Prop where
  trees_valid : ∀ r ∈ H.roots, r.Valid
  trees_heap : ∀ r ∈ H.roots, r.HeapOrdered
  roots_unmarked : ∀ r ∈ H.roots, r.marked = false
  min_head : MinAtHead H.roots

theorem empty_valid [LinearOrder κ] : (empty : FibHeap κ α).Valid :=
  ⟨by simp [empty], by simp [empty], by simp [empty], trivial⟩

@[simp] theorem empty_size : (empty : FibHeap κ α).size = 0 := rfl
@[simp] theorem empty_potential : (empty : FibHeap κ α).potential = 0 := rfl
@[simp] theorem empty_entries : (empty : FibHeap κ α).entries = [] := rfl

/-- Discarding a heap drops its potential to `0`, never increasing potential. -/
theorem discard_potential (H : FibHeap κ α) : (empty : FibHeap κ α).potential ≤ H.potential :=
  Nat.zero_le _

/-- Unified potential scaling factor `c_pot = cmp.costBound + 5`. -/
def potWeight [LinearOrder κ] (cmp : KeyCmp κ) : ℕ := cmp.costBound + 5

/-- Helper: insert a single root `t` into a `MinAtHead` root list in `O(1)` time. -/
def insertRoot [LinearOrder κ] (cmp : KeyCmp κ) (t : FibTree κ α)
    (rs : List (FibTree κ α)) : Comp (List (FibTree κ α)) :=
  match rs with
  | [] => Comp.emit .arrayWrite [t]
  | r :: rest =>
    Comp.bind (cmp.leM t.key r.key) fun le =>
      if le then Comp.emit .arrayWrite (t :: r :: rest)
      else Comp.emit .arrayWrite (r :: t :: rest)

theorem insertRoot_cost [LinearOrder κ] (cmp : KeyCmp κ) (t : FibTree κ α)
    (rs : List (FibTree κ α)) :
    (insertRoot cmp t rs).cost ≤ cmp.costBound + 1 := by
  cases rs with
  | nil => simp [insertRoot]
  | cons r rest =>
    unfold insertRoot; simp only [Comp.bind_cost']
    have hc := cmp.leM_cost t.key r.key
    split_ifs <;> simp <;> omega

theorem insertRoot_perm [LinearOrder κ] (cmp : KeyCmp κ) (t : FibTree κ α)
    (rs : List (FibTree κ α)) :
    (insertRoot cmp t rs).val.Perm (t :: rs) := by
  cases rs with
  | nil => exact List.Perm.refl _
  | cons r rest =>
    unfold insertRoot; simp only [Comp.bind_val']
    split_ifs
    · exact List.Perm.refl _
    · exact List.Perm.swap t r rest

theorem insertRoot_minAtHead [LinearOrder κ] (cmp : KeyCmp κ) (t : FibTree κ α)
    {rs : List (FibTree κ α)} (hm : MinAtHead rs) :
    MinAtHead (insertRoot cmp t rs).val := by
  cases rs with
  | nil => simp [insertRoot, MinAtHead]
  | cons r rest =>
    unfold insertRoot; simp only [Comp.bind_val']
    split_ifs with hle
    · have htr : t.key ≤ r.key := (cmp.leM_val _ _).mp hle
      intro r' hr'
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact htr
      · exact le_trans htr (hm r' hr')
    · have hrt : r.key ≤ t.key := le_of_not_ge fun h => hle ((cmp.leM_val _ _).mpr h)
      intro r' hr'
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact hrt
      · exact hm r' hr'

private theorem sizeList_perm {xs ys : List (FibTree κ α)} (hp : xs.Perm ys) :
    FibTree.sizeList xs = FibTree.sizeList ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [FibTree.sizeList, ih]
  | swap x y l => simp [FibTree.sizeList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem numMarkedList_perm {xs ys : List (FibTree κ α)} (hp : xs.Perm ys) :
    FibTree.numMarkedList xs = FibTree.numMarkedList ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [FibTree.numMarkedList, ih]
  | swap x y l => simp [FibTree.numMarkedList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem entriesList_perm {xs ys : List (FibTree κ α)} (hp : xs.Perm ys) :
    (FibTree.entriesList xs).Perm (FibTree.entriesList ys) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.append_left x.entries ih
  | swap x y l =>
    simp only [FibTree.entriesList, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! #### Operation 1: `insert` (Constant Amortized Cost) -/

/-- Insert `(k, v)` as a new singleton unmarked root in `O(1)` time. -/
def insert [LinearOrder κ] (cmp : KeyCmp κ) (H : FibHeap κ α) (k : κ) (v : α) :
    Comp (FibHeap κ α) :=
  Comp.map FibHeap.mk (insertRoot cmp (.node k v false []) H.roots)

theorem insert_valid [LinearOrder κ] (cmp : KeyCmp κ) {H : FibHeap κ α}
    (hv : H.Valid) (k : κ) (v : α) :
    (H.insert cmp k v).val.Valid := by
  have hp := insertRoot_perm cmp (.node k v false []) H.roots
  refine ⟨?_, ?_, ?_, insertRoot_minAtHead cmp _ hv.min_head⟩
  · intro r hr
    have hmem := hp.mem_iff.mp hr
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · trivial
    · exact hv.trees_valid r hmem
  · intro r hr
    have hmem := hp.mem_iff.mp hr
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · trivial
    · exact hv.trees_heap r hmem
  · intro r hr
    have hmem := hp.mem_iff.mp hr
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · rfl
    · exact hv.roots_unmarked r hmem

theorem insert_size [LinearOrder κ] (cmp : KeyCmp κ) (H : FibHeap κ α) (k : κ) (v : α) :
    (H.insert cmp k v).val.size = H.size + 1 := by
  change FibTree.sizeList (insertRoot cmp (.node k v false []) H.roots).val =
    FibTree.sizeList H.roots + 1
  rw [sizeList_perm (insertRoot_perm cmp _ _)]
  simp [FibTree.sizeList, FibTree.size]; omega

theorem insert_entries_perm [LinearOrder κ] (cmp : KeyCmp κ) (H : FibHeap κ α) (k : κ) (v : α) :
    (H.insert cmp k v).val.entries.Perm ((k, v) :: H.entries) := by
  change (FibTree.entriesList (insertRoot cmp (.node k v false []) H.roots).val).Perm
    ((k, v) :: FibTree.entriesList H.roots)
  simpa [FibTree.entriesList, FibTree.entries] using
    entriesList_perm (insertRoot_perm cmp (.node k v false []) H.roots)

/-- Lemma 3.3 (`insert`): constant amortized cost. -/
theorem insert_amortized [LinearOrder κ] (cmp : KeyCmp κ) (H : FibHeap κ α) (k : κ) (v : α) :
    (H.insert cmp k v).cost + potWeight cmp * (H.insert cmp k v).val.potential ≤
      potWeight cmp * H.potential + (2 * cmp.costBound + 6) := by
  have hp := insertRoot_perm cmp (.node k v false []) H.roots
  have hlen : (H.insert cmp k v).val.numRoots = H.numRoots + 1 := by
    change (insertRoot cmp _ H.roots).val.length = H.roots.length + 1
    rw [hp.length_eq]; simp
  have hmark : (H.insert cmp k v).val.numMarked = H.numMarked := by
    change FibTree.numMarkedList (insertRoot cmp _ H.roots).val = FibTree.numMarkedList H.roots
    rw [numMarkedList_perm hp]; simp [FibTree.numMarkedList, FibTree.numMarked]
  have hcost : (H.insert cmp k v).cost ≤ cmp.costBound + 1 := insertRoot_cost cmp _ _
  simp only [potential, potWeight, hlen, hmark]
  nlinarith

/-! #### Operation 2: `decreaseKey` (Cascading Cuts, Constant Amortized Cost) -/

/-- Decrease the key of node `v` to `newKey` (`newKey ≤ oldKey`), cutting it to the
root list and performing cascading cuts whenever heap order is violated. -/
def decreaseKey [LinearOrder κ] [DecidableEq α] (cmp : KeyCmp κ)
    (H : FibHeap κ α) (v : α) (newKey : κ) : Comp (FibHeap κ α) :=
  -- One array read to locate `v`'s handle in the forest.
  Comp.bind (Comp.emit .arrayRead ()) fun _ =>
    match H.roots with
    | [] => Comp.pure H
    | r :: rs =>
      match FibTree.findInTree v r with
      | some (focus, fs) =>
        match fs with
        | [] =>
          -- `focus = r` is already the min root; decreasing its key keeps it min.
          Comp.emit .arrayWrite ⟨focus.setKey newKey :: rs⟩
        | f :: fs' =>
          Comp.bind (cmp.leM f.pKey newKey) fun ok =>
            if ok then
              Comp.emit .arrayWrite ⟨FibTree.plug (focus.setKey newKey) (f :: fs') :: rs⟩
            else
              let cutNode := (focus.setKey newKey).setMarked false
              Comp.bind (FibTree.cascade (f :: fs') rs) fun rs' =>
                Comp.map FibHeap.mk (insertRoot cmp cutNode rs')
      | none =>
        match FibTree.findInList v rs with
        | none => Comp.pure H
        | some (focus, fs, other) =>
          match fs with
          | [] =>
            Comp.map FibHeap.mk (insertRoot cmp (focus.setKey newKey) (r :: other))
          | f :: fs' =>
            Comp.bind (cmp.leM f.pKey newKey) fun ok =>
              if ok then
                Comp.emit .arrayWrite ⟨r :: FibTree.plug (focus.setKey newKey) (f :: fs') :: other⟩
              else
                let cutNode := (focus.setKey newKey).setMarked false
                Comp.bind (FibTree.cascade (f :: fs') other) fun other' =>
                  Comp.map FibHeap.mk (insertRoot cmp cutNode (r :: other'))

private theorem setKey_valid {t : FibTree κ α} (k' : κ) : (t.setKey k').Valid ↔ t.Valid := by
  cases t; simp [FibTree.setKey, FibTree.Valid]

private theorem setKey_degree (t : FibTree κ α) (k' : κ) : (t.setKey k').degree = t.degree := by
  cases t; rfl

private theorem setKey_marked (t : FibTree κ α) (k' : κ) : (t.setKey k').marked = t.marked := by
  cases t; rfl

private theorem setKey_key (t : FibTree κ α) (k' : κ) : (t.setKey k').key = k' := by
  cases t; rfl

private theorem setKey_size (t : FibTree κ α) (k' : κ) : (t.setKey k').size = t.size := by
  cases t; rfl

private theorem setKey_numMarked (t : FibTree κ α) (k' : κ) :
    (t.setKey k').numMarked = t.numMarked := by
  cases t; rfl

private theorem setKey_heapOrdered [LinearOrder κ] {t : FibTree κ α} {k' : κ}
    (ho : t.HeapOrdered) (hle : k' ≤ t.key) : (t.setKey k').HeapOrdered := by
  cases t with
  | node k v m cs =>
    change FibTree.HeapOrderedChildren k' cs
    change FibTree.HeapOrderedChildren k cs at ho
    change k' ≤ k at hle
    induction cs with
    | nil => trivial
    | cons c rest ih => exact ⟨le_trans hle ho.1, ho.2.1, ih ho.2.2⟩

private theorem cascade_key_ge_all [LinearOrder κ] {t : FibTree κ α}
    {fs : List (FibTree.ParentFrame κ α)} {roots : List (FibTree κ α)} {k₀ : κ}
    (ho_plug : (FibTree.plug t fs).HeapOrdered)
    (hplug_ge : k₀ ≤ (FibTree.plug t fs).key)
    (hroots_ge : ∀ r ∈ roots, k₀ ≤ r.key) :
    ∀ r ∈ (FibTree.cascade fs roots).val, k₀ ≤ r.key := by
  induction fs generalizing t roots with
  | nil => exact hroots_ge
  | cons f fs ih =>
    cases fs with
    | nil =>
      intro r hr
      simp only [FibTree.cascade, Comp.emitN_val, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hplug_ge
      · exact hroots_ge r hr
    | cons g rest =>
      simp only [FibTree.cascade]
      split_ifs with hpm
      · simp only [Comp.bind_val']
        let tf := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older)
        have hfk : (FibTree.plug tf (g :: rest)).key ≤ f.pKey := FibTree.plug_key_le_node ho_plug
        apply ih (t := tf) ho_plug hplug_ge
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact le_trans hplug_ge hfk
        · exact hroots_ge r hr
      · intro r hr
        simp only [Comp.emitN_val, List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [FibTree.plug_key_eq_of_cons (t := FibTree.node f.pKey f.pVal f.pMarked (f.younger ++ t :: f.older))
            (List.cons_ne_nil g rest)]
          exact hplug_ge
        · exact hroots_ge r hr

theorem decreaseKey_valid [LinearOrder κ] [DecidableEq α] (cmp : KeyCmp κ)
    {H : FibHeap κ α} (hv : H.Valid) (v : α) (newKey : κ)
    (hle : ∀ k, (k, v) ∈ H.entries → newKey ≤ k) :
    (H.decreaseKey cmp v newKey).val.Valid := by
  unfold decreaseKey
  simp only [Comp.bind_val']
  cases hroots : H.roots with
  | nil => simpa [hroots] using hv
  | cons r rs =>
    dsimp only
    have hr_v : r.Valid := hv.trees_valid r (by simp [hroots])
    have hr_h : r.HeapOrdered := hv.trees_heap r (by simp [hroots])
    have hr_m : r.marked = false := hv.roots_unmarked r (by simp [hroots])
    have hrs_v : ∀ x ∈ rs, x.Valid := fun x hx => hv.trees_valid x (by simp [hroots, hx])
    have hrs_h : ∀ x ∈ rs, x.HeapOrdered := fun x hx => hv.trees_heap x (by simp [hroots, hx])
    have hrs_m : ∀ x ∈ rs, x.marked = false := fun x hx => hv.roots_unmarked x (by simp [hroots, hx])
    have hmin : ∀ x ∈ rs, r.key ≤ x.key := by
      have hm := hv.min_head; rw [hroots] at hm; exact hm
    cases hft : FibTree.findInTree v r with
    | some p =>
      obtain ⟨focus, fs⟩ := p
      dsimp only
      obtain ⟨hfv, hplug⟩ := FibTree.findInTree_spec v r focus fs hft
      have hfk_le : newKey ≤ focus.key := by
        apply hle
        change (focus.key, v) ∈ FibTree.entriesList H.roots
        rw [hroots]; simp only [FibTree.entriesList, List.mem_append]; left
        rw [← hplug]
        apply (FibTree.plug_entries_perm focus fs).mem_iff.mpr
        apply List.mem_append_left
        rw [← hfv]; cases focus; simp [FibTree.entries, FibTree.key, FibTree.val]
      have hfv_t : focus.Valid := FibTree.valid_of_plug (hplug.symm ▸ hr_v)
      have hfh_t : focus.HeapOrdered := FibTree.heapOrdered_of_plug (hplug.symm ▸ hr_h)
      cases fs with
      | nil =>
        simp only [Comp.emit_val]
        simp only [FibTree.plug] at hplug; subst hplug
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact (setKey_valid _).mpr hr_v
          · exact hrs_v x hx
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact setKey_heapOrdered hr_h hfk_le
          · exact hrs_h x hx
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [setKey_marked]; exact hr_m
          · exact hrs_m x hx
        · intro x hx
          rw [setKey_key]
          exact le_trans hfk_le (hmin x hx)
      | cons f fs' =>
        simp only [Comp.bind_val']
        split_ifs with hok
        · simp only [Comp.emit_val]
          have hpk : f.pKey ≤ newKey := (cmp.leM_val _ _).mp hok
          have hplug_v : (FibTree.plug (focus.setKey newKey) (f :: fs')).Valid :=
            FibTree.plug_replace_valid (hplug.symm ▸ hr_v) ((setKey_valid _).mpr hfv_t)
              (setKey_degree _ _) (setKey_marked _ _)
          have hplug_h : (FibTree.plug (focus.setKey newKey) (f :: fs')).HeapOrdered :=
            FibTree.plug_replace_heapOrdered (hplug.symm ▸ hr_h)
              (setKey_heapOrdered hfh_t hfk_le) (by rw [setKey_key]; exact hfk_le)
              (fun f0 _ hf0 => by cases hf0; rw [setKey_key]; exact hpk)
          have hplug_m : (FibTree.plug (focus.setKey newKey) (f :: fs')).marked = false := by
            rw [FibTree.plug_marked_eq (t := focus) (List.cons_ne_nil f fs') (focus.setKey newKey), hplug]
            exact hr_m
          have hplug_k : (FibTree.plug (focus.setKey newKey) (f :: fs')).key = r.key := by
            rw [FibTree.plug_key_eq_of_cons (t := focus) (List.cons_ne_nil f fs'), hplug]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx; exact hplug_v; exact hrs_v x hx
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx; exact hplug_h; exact hrs_h x hx
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx; exact hplug_m; exact hrs_m x hx
          · intro x hx; rw [hplug_k]; exact hmin x hx
        · simp only [Comp.bind_val', comp_map_val]
          let cutNode := (focus.setKey newKey).setMarked false
          have hcv := FibTree.cascade_valid (hplug.symm ▸ hr_v) (hplug.symm ▸ hr_m)
            (fun x hx => ⟨hrs_v x hx, hrs_m x hx⟩)
          have hch := FibTree.cascade_heapOrdered (hplug.symm ▸ hr_h) hrs_h
          obtain ⟨hd, tl, hceq, hhdk, htl⟩ := FibTree.cascade_head_key
            (List.cons_ne_nil f fs') (hplug.symm ▸ hr_h) (fun x hx => hplug.symm ▸ hmin x hx)
          have hmin_c : MinAtHead (FibTree.cascade (f :: fs') rs).val := by
            rw [hceq]; intro x hx; rw [hhdk]; exact htl x hx
          have hperm := insertRoot_perm cmp cutNode (FibTree.cascade (f :: fs') rs).val
          refine ⟨?_, ?_, ?_, insertRoot_minAtHead cmp cutNode hmin_c⟩
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact (FibTree.valid_setMarked _ _).mpr ((setKey_valid _).mpr hfv_t)
            · exact (hcv x hm).1
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact (FibTree.heapOrdered_setMarked _ _).mpr (setKey_heapOrdered hfh_t hfk_le)
            · exact hch x hm
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact FibTree.marked_setMarked _ _
            · exact (hcv x hm).2
    | none =>
      dsimp only
      cases hfl : FibTree.findInList v rs with
      | none => simpa [hroots] using hv
      | some q =>
        obtain ⟨focus, fs, other⟩ := q
        dsimp only
        obtain ⟨hfv, hperm_rs⟩ := FibTree.findInList_spec v rs focus fs other hfl
        have hp_mem : FibTree.plug focus fs ∈ rs := hperm_rs.mem_iff.mp (by simp)
        have hp_v : (FibTree.plug focus fs).Valid := hrs_v _ hp_mem
        have hp_h : (FibTree.plug focus fs).HeapOrdered := hrs_h _ hp_mem
        have hp_m : (FibTree.plug focus fs).marked = false := hrs_m _ hp_mem
        have hother_mem : ∀ x ∈ other, x ∈ rs := fun x hx => hperm_rs.mem_iff.mp (by simp [hx])
        have hfk_le : newKey ≤ focus.key := by
          apply hle
          change (focus.key, v) ∈ FibTree.entriesList H.roots
          rw [hroots]; simp only [FibTree.entriesList, List.mem_append]; right
          apply (entriesList_perm hperm_rs).mem_iff.mp
          simp only [FibTree.entriesList, List.mem_append]; left
          apply (FibTree.plug_entries_perm focus fs).mem_iff.mpr
          apply List.mem_append_left
          rw [← hfv]; cases focus; simp [FibTree.entries, FibTree.key, FibTree.val]
        have hfv_t : focus.Valid := FibTree.valid_of_plug hp_v
        have hfh_t : focus.HeapOrdered := FibTree.heapOrdered_of_plug hp_h
        cases fs with
        | nil =>
          simp only [comp_map_val]
          simp only [FibTree.plug] at hp_m hp_v hp_h
          have hmin_ro : MinAtHead (r :: other) := fun x hx => hmin x (hother_mem x hx)
          have hperm := insertRoot_perm cmp (focus.setKey newKey) (r :: other)
          refine ⟨?_, ?_, ?_, insertRoot_minAtHead cmp _ hmin_ro⟩
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | rfl | hm
            · exact (setKey_valid _).mpr hfv_t
            · exact hr_v
            · exact hrs_v x (hother_mem x hm)
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | rfl | hm
            · exact setKey_heapOrdered hfh_t hfk_le
            · exact hr_h
            · exact hrs_h x (hother_mem x hm)
          · intro x hx
            have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
            rcases hm with rfl | rfl | hm
            · rw [setKey_marked]; exact hp_m
            · exact hr_m
            · exact hrs_m x (hother_mem x hm)
        | cons f fs' =>
          simp only [Comp.bind_val']
          split_ifs with hok
          · simp only [Comp.emit_val]
            have hpk : f.pKey ≤ newKey := (cmp.leM_val _ _).mp hok
            have hplug_v : (FibTree.plug (focus.setKey newKey) (f :: fs')).Valid :=
              FibTree.plug_replace_valid hp_v ((setKey_valid _).mpr hfv_t)
                (setKey_degree _ _) (setKey_marked _ _)
            have hplug_h : (FibTree.plug (focus.setKey newKey) (f :: fs')).HeapOrdered :=
              FibTree.plug_replace_heapOrdered hp_h
                (setKey_heapOrdered hfh_t hfk_le) (by rw [setKey_key]; exact hfk_le)
                (fun f0 _ hf0 => by cases hf0; rw [setKey_key]; exact hpk)
            have hplug_m : (FibTree.plug (focus.setKey newKey) (f :: fs')).marked = false := by
              rw [FibTree.plug_marked_eq (t := focus) (List.cons_ne_nil f fs') (focus.setKey newKey)]
              exact hp_m
            have hplug_k : (FibTree.plug (focus.setKey newKey) (f :: fs')).key =
                (FibTree.plug focus (f :: fs')).key :=
              FibTree.plug_key_eq_of_cons (t := focus) (List.cons_ne_nil f fs')
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | hx
              · exact hr_v
              · exact hplug_v
              · exact hrs_v x (hother_mem x hx)
            · intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | hx
              · exact hr_h
              · exact hplug_h
              · exact hrs_h x (hother_mem x hx)
            · intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | hx
              · exact hr_m
              · exact hplug_m
              · exact hrs_m x (hother_mem x hx)
            · intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · rw [hplug_k]; exact hmin _ hp_mem
              · exact hmin x (hother_mem x hx)
          · simp only [Comp.bind_val', comp_map_val]
            let cutNode := (focus.setKey newKey).setMarked false
            have hcv := FibTree.cascade_valid hp_v hp_m
              (fun x hx => ⟨hrs_v x (hother_mem x hx), hrs_m x (hother_mem x hx)⟩)
            have hch := FibTree.cascade_heapOrdered hp_h (fun x hx => hrs_h x (hother_mem x hx))
            have hge := cascade_key_ge_all hp_h (hmin _ hp_mem)
              (fun x hx => hmin x (hother_mem x hx))
            have hmin_c : MinAtHead (r :: (FibTree.cascade (f :: fs') other).val) := hge
            have hperm := insertRoot_perm cmp cutNode (r :: (FibTree.cascade (f :: fs') other).val)
            refine ⟨?_, ?_, ?_, insertRoot_minAtHead cmp cutNode hmin_c⟩
            · intro x hx
              have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
              rcases hm with rfl | rfl | hm
              · exact (FibTree.valid_setMarked _ _).mpr ((setKey_valid _).mpr hfv_t)
              · exact hr_v
              · exact (hcv x hm).1
            · intro x hx
              have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
              rcases hm with rfl | rfl | hm
              · exact (FibTree.heapOrdered_setMarked _ _).mpr (setKey_heapOrdered hfh_t hfk_le)
              · exact hr_h
              · exact hch x hm
            · intro x hx
              have hm := hperm.mem_iff.mp hx; simp only [List.mem_cons] at hm
              rcases hm with rfl | rfl | hm
              · exact FibTree.marked_setMarked _ _
              · exact hr_m
              · exact (hcv x hm).2

theorem decreaseKey_size [LinearOrder κ] [DecidableEq α] (cmp : KeyCmp κ)
    (H : FibHeap κ α) (v : α) (newKey : κ) :
    (H.decreaseKey cmp v newKey).val.size = H.size := by
  unfold decreaseKey
  simp only [Comp.bind_val']
  cases hroots : H.roots with
  | nil => simp [size, hroots]
  | cons r rs =>
    dsimp only
    cases hft : FibTree.findInTree v r with
    | some p =>
      obtain ⟨focus, fs⟩ := p
      dsimp only
      obtain ⟨_, hplug⟩ := FibTree.findInTree_spec v r focus fs hft
      cases fs with
      | nil =>
        simp only [FibTree.plug] at hplug; subst hplug
        simp [size, hroots, FibTree.sizeList, setKey_size]
      | cons f fs' =>
        simp only [Comp.bind_val']
        split_ifs
        · simp only [Comp.emit_val, size, hroots, FibTree.sizeList, ← hplug, FibTree.plug_size,
            setKey_size]
        · simp only [Comp.bind_val', comp_map_val, size, hroots]
          rw [sizeList_perm (insertRoot_perm cmp _ _)]
          simp only [FibTree.sizeList, FibTree.size_setMarked, setKey_size]
          have hcs := FibTree.cascade_size (t := focus) (roots := rs) (List.cons_ne_nil f fs')
          rw [hplug] at hcs
          omega
    | none =>
      dsimp only
      cases hfl : FibTree.findInList v rs with
      | none => simp [size, hroots]
      | some q =>
        obtain ⟨focus, fs, other⟩ := q
        dsimp only
        obtain ⟨_, hperm_rs⟩ := FibTree.findInList_spec v rs focus fs other hfl
        have hsrs := sizeList_perm hperm_rs
        cases fs with
        | nil =>
          simp only [comp_map_val, size, hroots]
          rw [sizeList_perm (insertRoot_perm cmp _ _)]
          simp only [FibTree.sizeList, setKey_size, FibTree.plug] at hsrs ⊢
          omega
        | cons f fs' =>
          simp only [Comp.bind_val']
          split_ifs
          · simp only [Comp.emit_val, size, hroots, FibTree.sizeList, ← hsrs,
              FibTree.plug_size, setKey_size]
          · simp only [Comp.bind_val', comp_map_val, size, hroots]
            rw [sizeList_perm (insertRoot_perm cmp _ _)]
            simp only [FibTree.sizeList, FibTree.size_setMarked, setKey_size]
            have hcs := FibTree.cascade_size (t := focus) (roots := other) (List.cons_ne_nil f fs')
            simp only [FibTree.sizeList] at hsrs
            omega

/-- When `v` is present in `H` (with unique entry `(oldKey, v)`), `decreaseKey`
replaces that entry's key with `newKey` and leaves all other entries unchanged. -/
theorem decreaseKey_entries_perm [LinearOrder κ] [DecidableEq α] (cmp : KeyCmp κ)
    (H : FibHeap κ α) (v : α) (newKey : κ)
    (hmem : ∃ oldKey, (oldKey, v) ∈ H.entries) :
    ∃ oldKey rest, H.entries.Perm ((oldKey, v) :: rest) ∧
      (H.decreaseKey cmp v newKey).val.entries.Perm ((newKey, v) :: rest) := by
  have hsetKey_ent : ∀ (t : FibTree κ α), ∃ rest_t,
      t.entries = (t.key, t.val) :: rest_t ∧ (t.setKey newKey).entries = (newKey, t.val) :: rest_t := by
    intro t; cases t with | node k w m cs => exact ⟨FibTree.entriesList cs, rfl, rfl⟩
  unfold decreaseKey
  simp only [Comp.bind_val']
  cases hroots : H.roots with
  | nil => rcases hmem with ⟨_, h⟩; simp [entries, hroots, FibTree.entriesList] at h
  | cons r rs =>
    dsimp only
    cases hft : FibTree.findInTree v r with
    | some p =>
      obtain ⟨focus, fs⟩ := p
      dsimp only
      obtain ⟨hfv, hplug⟩ := FibTree.findInTree_spec v r focus fs hft
      obtain ⟨rest_f, hfe1, hfe2⟩ := hsetKey_ent focus
      cases fs with
      | nil =>
        simp only [FibTree.plug] at hplug; subst hplug
        refine ⟨focus.key, rest_f ++ FibTree.entriesList rs, ?_, ?_⟩
        · simp [entries, hroots, FibTree.entriesList, hfe1, hfv]
        · simp [entries, FibTree.entriesList, hfe2, hfv]
      | cons f fs' =>
        let fsEnt := (f :: fs').flatMap
          (fun fr => (fr.pKey, fr.pVal) :: (FibTree.entriesList fr.younger ++ FibTree.entriesList fr.older))
        refine ⟨focus.key, rest_f ++ fsEnt ++ FibTree.entriesList rs, ?_, ?_⟩
        · change (FibTree.entriesList H.roots).Perm _
          rw [hroots]; simp only [FibTree.entriesList, ← hplug]
          have hp := FibTree.plug_entries_perm focus (f :: fs')
          rw [hfe1, hfv] at hp
          simpa [fsEnt, List.append_assoc] using List.Perm.append_right (FibTree.entriesList rs) hp
        · simp only [Comp.bind_val']
          split_ifs
          · simp only [Comp.emit_val, entries, FibTree.entriesList]
            have hp := FibTree.plug_entries_perm (focus.setKey newKey) (f :: fs')
            rw [hfe2, hfv] at hp
            simpa [fsEnt, List.append_assoc] using List.Perm.append_right (FibTree.entriesList rs) hp
          · simp only [Comp.bind_val', comp_map_val, entries]
            have hp1 := entriesList_perm (insertRoot_perm cmp ((focus.setKey newKey).setMarked false)
              (FibTree.cascade (f :: fs') rs).val)
            have hp2 := FibTree.cascade_entries_perm (t := focus) (roots := rs) (List.cons_ne_nil f fs')
            have hp3 := FibTree.plug_entries_perm focus (f :: fs')
            -- `focus.entries ++ cascade.entries ~ plug.entries ++ rs.entries ~ focus.entries ++ fsEnt ++ rs.entries`
            have hce : (FibTree.entriesList (FibTree.cascade (f :: fs') rs).val).Perm
                (fsEnt ++ FibTree.entriesList rs) := by
              apply (List.perm_append_left_iff focus.entries).mp
              exact hp2.trans ((List.Perm.append_right _ hp3).trans (by rw [List.append_assoc]))
            refine hp1.trans ?_
            simp only [FibTree.entriesList, FibTree.entries_setMarked, hfe2, hfv, List.cons_append,
              List.append_assoc]
            exact List.Perm.cons (newKey, v) (List.Perm.append_left rest_f hce)
    | none =>
      have hmem_rs : ∃ oldKey, (oldKey, v) ∈ FibTree.entriesList rs := by
        rcases hmem with ⟨k0, hk0⟩
        change (k0, v) ∈ FibTree.entriesList H.roots at hk0
        rw [hroots] at hk0; simp only [FibTree.entriesList, List.mem_append] at hk0
        rcases hk0 with hr | hrs
        · have hs := FibTree.findInTree_some_of_mem v r ⟨k0, hr⟩
          rw [hft] at hs; simp at hs
        · exact ⟨k0, hrs⟩
      have hfl_some := FibTree.findInList_some_of_mem v rs hmem_rs
      cases hfl : FibTree.findInList v rs with
      | none => rw [hfl] at hfl_some; simp at hfl_some
      | some q =>
        obtain ⟨focus, fs, other⟩ := q
        dsimp only
        obtain ⟨hfv, hperm_rs⟩ := FibTree.findInList_spec v rs focus fs other hfl
        have hep_rs := entriesList_perm hperm_rs
        obtain ⟨rest_f, hfe1, hfe2⟩ := hsetKey_ent focus
        cases fs with
        | nil =>
          simp only [FibTree.plug] at hep_rs
          refine ⟨focus.key, rest_f ++ r.entries ++ FibTree.entriesList other, ?_, ?_⟩
          · change (FibTree.entriesList H.roots).Perm _
            rw [hroots]; simp only [FibTree.entriesList]
            have h1 : (r.entries ++ FibTree.entriesList rs).Perm
                (r.entries ++ (focus.entries ++ FibTree.entriesList other)) :=
              List.Perm.append_left _ hep_rs.symm
            refine h1.trans ?_
            rw [hfe1, hfv, ← List.append_assoc]
            have h2 : (r.entries ++ (focus.key, v) :: rest_f).Perm ((focus.key, v) :: (rest_f ++ r.entries)) :=
              List.perm_append_comm.trans (by simp)
            simpa only [List.cons_append, List.append_assoc] using List.Perm.append_right _ h2
          · simp only [comp_map_val, entries]
            have hp1 := entriesList_perm (insertRoot_perm cmp (focus.setKey newKey) (r :: other))
            refine hp1.trans ?_
            simp only [FibTree.entriesList, hfe2, hfv, List.cons_append, List.append_assoc]
            exact List.Perm.refl _
        | cons f fs' =>
          let fsEnt := (f :: fs').flatMap
            (fun fr => (fr.pKey, fr.pVal) :: (FibTree.entriesList fr.younger ++ FibTree.entriesList fr.older))
          refine ⟨focus.key, rest_f ++ fsEnt ++ r.entries ++ FibTree.entriesList other, ?_, ?_⟩
          · change (FibTree.entriesList H.roots).Perm _
            rw [hroots]; simp only [FibTree.entriesList]
            have h1 : (r.entries ++ FibTree.entriesList rs).Perm
                (r.entries ++ ((FibTree.plug focus (f :: fs')).entries ++ FibTree.entriesList other)) :=
              List.Perm.append_left _ hep_rs.symm
            have hp3 := FibTree.plug_entries_perm focus (f :: fs')
            rw [hfe1, hfv] at hp3
            refine h1.trans ?_
            have h2 : (r.entries ++ ((FibTree.plug focus (f :: fs')).entries ++ FibTree.entriesList other)).Perm
                ((FibTree.plug focus (f :: fs')).entries ++ (r.entries ++ FibTree.entriesList other)) := by
              rw [← List.append_assoc, ← List.append_assoc]
              exact List.Perm.append_right _ List.perm_append_comm
            refine h2.trans ?_
            simpa [fsEnt, List.append_assoc] using List.Perm.append_right _ hp3
          · simp only [Comp.bind_val']
            split_ifs
            · simp only [Comp.emit_val, entries, FibTree.entriesList]
              have hp3 := FibTree.plug_entries_perm (focus.setKey newKey) (f :: fs')
              rw [hfe2, hfv] at hp3
              have hsw : (r.entries ++ ((FibTree.plug (focus.setKey newKey) (f :: fs')).entries ++
                    FibTree.entriesList other)).Perm
                  ((FibTree.plug (focus.setKey newKey) (f :: fs')).entries ++
                    (r.entries ++ FibTree.entriesList other)) := by
                rw [← List.append_assoc, ← List.append_assoc]
                exact List.Perm.append_right _ List.perm_append_comm
              refine hsw.trans ?_
              simpa [fsEnt, List.append_assoc] using List.Perm.append_right _ hp3
            · simp only [Comp.bind_val', comp_map_val, entries]
              have hp1 := entriesList_perm (insertRoot_perm cmp ((focus.setKey newKey).setMarked false)
                (r :: (FibTree.cascade (f :: fs') other).val))
              have hp2 := FibTree.cascade_entries_perm (t := focus) (roots := other) (List.cons_ne_nil f fs')
              have hp3 := FibTree.plug_entries_perm focus (f :: fs')
              have hce : (FibTree.entriesList (FibTree.cascade (f :: fs') other).val).Perm
                  (fsEnt ++ FibTree.entriesList other) := by
                apply (List.perm_append_left_iff focus.entries).mp
                exact hp2.trans ((List.Perm.append_right _ hp3).trans (by rw [List.append_assoc]))
              refine hp1.trans ?_
              simp only [FibTree.entriesList, FibTree.entries_setMarked, hfe2, hfv, List.cons_append]
              apply List.Perm.cons (newKey, v)
              have hsw : (r.entries ++ FibTree.entriesList (FibTree.cascade (f :: fs') other).val).Perm
                  (fsEnt ++ (r.entries ++ FibTree.entriesList other)) := by
                have s1 := List.Perm.append_left r.entries hce
                have s2 : (r.entries ++ (fsEnt ++ FibTree.entriesList other)).Perm
                    (fsEnt ++ (r.entries ++ FibTree.entriesList other)) := by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.Perm.append_right _ List.perm_append_comm
                exact s1.trans s2
              simpa [List.append_assoc] using List.Perm.append_left rest_f hsw

/-- Lemma 3.3 (`decreaseKey`): constant amortized cost with cascading cuts. -/
theorem decreaseKey_amortized [LinearOrder κ] [DecidableEq α] (cmp : KeyCmp κ)
    (H : FibHeap κ α) (v : α) (newKey : κ) :
    (H.decreaseKey cmp v newKey).cost + potWeight cmp * (H.decreaseKey cmp v newKey).val.potential ≤
      potWeight cmp * H.potential + (5 * cmp.costBound + 25) := by
  have hc3 : 3 ≤ potWeight cmp := by unfold potWeight; omega
  unfold decreaseKey
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.bind_val']
  cases hroots : H.roots with
  | nil => simp [hroots]; omega
  | cons r rs =>
    dsimp only
    have hpotH : H.potential = (1 + rs.length) + 2 * (r.numMarked + FibTree.numMarkedList rs) := by
      simp [potential, numRoots, numMarked, hroots, FibTree.numMarkedList]; omega
    cases hft : FibTree.findInTree v r with
    | some p =>
      obtain ⟨focus, fs⟩ := p
      dsimp only
      obtain ⟨_, hplug⟩ := FibTree.findInTree_spec v r focus fs hft
      cases fs with
      | nil =>
        simp only [FibTree.plug] at hplug; subst hplug
        rw [hpotH]
        simp only [Comp.emit_cost, Comp.emit_val, potential, numRoots, numMarked,
          List.length_cons, FibTree.numMarkedList, setKey_numMarked]
        nlinarith
      | cons f fs' =>
        simp only [Comp.bind_cost', Comp.bind_val']
        have hcmp := cmp.leM_cost f.pKey newKey
        split_ifs
        · rw [hpotH]
          simp only [Comp.emit_cost, Comp.emit_val, potential, numRoots, numMarked,
            List.length_cons, FibTree.numMarkedList, FibTree.plug_numMarked, setKey_numMarked]
          have hrm : r.numMarked = focus.numMarked +
              (f :: fs').foldr (fun fr acc => (if fr.pMarked then 1 else 0) +
                FibTree.numMarkedList fr.younger + FibTree.numMarkedList fr.older + acc) 0 := by
            rw [← hplug, FibTree.plug_numMarked]
          rw [hrm]; nlinarith
        · simp only [Comp.bind_cost', comp_map_cost, Comp.bind_val', comp_map_val]
          let cutNode := (focus.setKey newKey).setMarked false
          have hir_c := insertRoot_cost cmp cutNode (FibTree.cascade (f :: fs') rs).val
          have hir_p := insertRoot_perm cmp cutNode (FibTree.cascade (f :: fs') rs).val
          have hcas := FibTree.cascade_amortized (t := focus) (roots := rs)
            (List.cons_ne_nil f fs') (potWeight cmp) hc3
          rw [hplug] at hcas
          have hcut_m : cutNode.numMarked ≤ focus.numMarked := by
            simp only [cutNode]
            exact le_trans (FibTree.numMarked_setMarked_false_le _) (le_of_eq (setKey_numMarked _ _))
          have hpot_after : (⟨(insertRoot cmp cutNode (FibTree.cascade (f :: fs') rs).val).val⟩ : FibHeap κ α).potential
              = 1 + 2 * cutNode.numMarked + FibTree.listPot (FibTree.cascade (f :: fs') rs).val := by
            simp only [potential, numRoots, numMarked, FibTree.listPot]
            rw [hir_p.length_eq, numMarkedList_perm hir_p]
            simp [FibTree.numMarkedList]; omega
          rw [hpot_after, hpotH]
          unfold potWeight at hcas ⊢
          nlinarith
    | none =>
      dsimp only
      cases hfl : FibTree.findInList v rs with
      | none => simp [hroots]; omega
      | some q =>
        obtain ⟨focus, fs, other⟩ := q
        dsimp only
        obtain ⟨_, hperm_rs⟩ := FibTree.findInList_spec v rs focus fs other hfl
        have hlen_rs : rs.length = 1 + other.length := by rw [← hperm_rs.length_eq]; simp; omega
        have hmk_rs : FibTree.numMarkedList rs =
            (FibTree.plug focus fs).numMarked + FibTree.numMarkedList other := by
          rw [← numMarkedList_perm hperm_rs]; rfl
        cases fs with
        | nil =>
          simp only [comp_map_cost, comp_map_val]
          simp only [FibTree.plug] at hmk_rs
          have hir_c := insertRoot_cost cmp (focus.setKey newKey) (r :: other)
          have hir_p := insertRoot_perm cmp (focus.setKey newKey) (r :: other)
          have hpot_after : (⟨(insertRoot cmp (focus.setKey newKey) (r :: other)).val⟩ : FibHeap κ α).potential
              = H.potential := by
            rw [hpotH, hlen_rs, hmk_rs]
            simp only [potential, numRoots, numMarked]
            rw [hir_p.length_eq, numMarkedList_perm hir_p]
            simp [FibTree.numMarkedList, setKey_numMarked]; omega
          rw [hpot_after]; nlinarith
        | cons f fs' =>
          simp only [Comp.bind_cost', Comp.bind_val']
          have hcmp := cmp.leM_cost f.pKey newKey
          split_ifs
          · rw [hpotH, hlen_rs, hmk_rs]
            simp only [Comp.emit_cost, Comp.emit_val, potential, numRoots, numMarked,
              List.length_cons, FibTree.numMarkedList, FibTree.plug_numMarked, setKey_numMarked]
            nlinarith
          · simp only [Comp.bind_cost', comp_map_cost, Comp.bind_val', comp_map_val]
            let cutNode := (focus.setKey newKey).setMarked false
            have hir_c := insertRoot_cost cmp cutNode (r :: (FibTree.cascade (f :: fs') other).val)
            have hir_p := insertRoot_perm cmp cutNode (r :: (FibTree.cascade (f :: fs') other).val)
            have hcas := FibTree.cascade_amortized (t := focus) (roots := other)
              (List.cons_ne_nil f fs') (potWeight cmp) hc3
            have hcut_m : cutNode.numMarked ≤ focus.numMarked := by
              simp only [cutNode]
              exact le_trans (FibTree.numMarked_setMarked_false_le _) (le_of_eq (setKey_numMarked _ _))
            have hpot_after : (⟨(insertRoot cmp cutNode (r :: (FibTree.cascade (f :: fs') other).val)).val⟩ : FibHeap κ α).potential
                = 2 + 2 * cutNode.numMarked + 2 * r.numMarked +
                  FibTree.listPot (FibTree.cascade (f :: fs') other).val := by
              simp only [potential, numRoots, numMarked, FibTree.listPot]
              rw [hir_p.length_eq, numMarkedList_perm hir_p]
              simp [FibTree.numMarkedList]; omega
            rw [hpot_after, hpotH, hlen_rs, hmk_rs]
            unfold potWeight at hcas ⊢
            nlinarith

/-! #### Operation 3: `extractMin` (Degree-Array Consolidation, `O(1 + log(s + 1))` Amortized Cost) -/

/-- Promote children of the extracted minimum root to unmarked roots. -/
def unmarkList : List (FibTree κ α) → Comp (List (FibTree κ α))
  | [] => Comp.pure []
  | c :: cs =>
    Comp.bind (Comp.emit .arrayWrite (c.setMarked false)) fun c' =>
      Comp.map (c' :: ·) (unmarkList cs)

theorem unmarkList_cost (cs : List (FibTree κ α)) : (unmarkList cs).cost = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [unmarkList, ih]; omega

theorem unmarkList_length (cs : List (FibTree κ α)) : (unmarkList cs).val.length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [unmarkList, ih]

theorem unmarkList_size (cs : List (FibTree κ α)) :
    FibTree.sizeList (unmarkList cs).val = FibTree.sizeList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [unmarkList, FibTree.sizeList, FibTree.size_setMarked, ih]

theorem unmarkList_numMarked_le (cs : List (FibTree κ α)) :
    FibTree.numMarkedList (unmarkList cs).val ≤ FibTree.numMarkedList cs := by
  induction cs with
  | nil => exact le_refl 0
  | cons c cs ih =>
    simp only [unmarkList, Comp.bind_val', Comp.emit_val, comp_map_val, FibTree.numMarkedList]
    have h1 := FibTree.numMarked_setMarked_false_le c
    omega

theorem unmarkList_entries (cs : List (FibTree κ α)) :
    FibTree.entriesList (unmarkList cs).val = FibTree.entriesList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [unmarkList, FibTree.entriesList, FibTree.entries_setMarked, ih]

theorem unmarkList_props [LinearOrder κ] {pk : κ} {cs : List (FibTree κ α)}
    (hv : FibTree.ValidChildren cs) (ho : FibTree.HeapOrderedChildren pk cs) :
    ∀ r ∈ (unmarkList cs).val, r.Valid ∧ r.HeapOrdered ∧ r.marked = false := by
  induction cs with
  | nil => intro _ h; simp [unmarkList] at h
  | cons c cs ih =>
    intro r hr
    simp only [unmarkList, Comp.bind_val', Comp.emit_val, comp_map_val, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨(FibTree.valid_setMarked _ _).mpr hv.1,
        (FibTree.heapOrdered_setMarked _ _).mpr ho.2.1, FibTree.marked_setMarked _ _⟩
    · exact ih hv.2.2 ho.2.2 r hr

/-- Number of occupied slots in a degree-indexed consolidation table. -/
def tableOcc {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) : ℕ :=
  (Finset.univ.filter fun i : Fin D => (tbl i).isSome).card

/-- Sum of tree sizes stored in a degree table. -/
def tableSize {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) : ℕ :=
  ∑ i : Fin D, match tbl i with | none => 0 | some t => t.size

/-- Sum of marked nodes in a degree table. -/
def tableMarked {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) : ℕ :=
  ∑ i : Fin D, match tbl i with | none => 0 | some t => t.numMarked

/-- Collect all trees stored in a degree table into a list (in index order). -/
def tableTrees {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) : List (FibTree κ α) :=
  (List.finRange D).filterMap tbl

/-- Degree-table invariant: every slot `i` holds a valid, heap-ordered, unmarked
tree of exact degree `i.val`. -/
def TableValid [LinearOrder κ] {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) : Prop :=
  ∀ (i : Fin D) (t : FibTree κ α), tbl i = some t →
    t.Valid ∧ t.HeapOrdered ∧ t.marked = false ∧ t.degree = i.val

private theorem tableOcc_le {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) :
    tableOcc tbl ≤ D := by
  calc tableOcc tbl ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = D := Fintype.card_fin D

private theorem tableOcc_update_some {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (hi : tbl i = none) (t : FibTree κ α) :
    tableOcc (Function.update tbl i (some t)) = tableOcc tbl + 1 := by
  unfold tableOcc
  have hset : Finset.univ.filter (fun j : Fin D => (Function.update tbl i (some t) j).isSome) =
      Insert.insert i (Finset.univ.filter fun j : Fin D => (tbl j).isSome) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp [Function.update_self]
    · simp [hji]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hi]

private theorem tableOcc_update_none {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (t : FibTree κ α) (hi : tbl i = some t) :
    tableOcc (Function.update tbl i none) + 1 = tableOcc tbl := by
  unfold tableOcc
  have hset : Finset.univ.filter (fun j : Fin D => (tbl j).isSome) =
      Insert.insert i (Finset.univ.filter fun j : Fin D => (Function.update tbl i none j).isSome) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [hset, Finset.card_insert_of_notMem]
  simp [Function.update_self]

private theorem tableSize_update_some {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (hi : tbl i = none) (t : FibTree κ α) :
    tableSize (Function.update tbl i (some t)) = tableSize tbl + t.size := by
  unfold tableSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hi]
  have hrest : ∑ x ∈ Finset.univ.erase i, (match Function.update tbl i (some t) x with
      | none => 0 | some u => u.size) =
      ∑ x ∈ Finset.univ.erase i, (match tbl x with | none => 0 | some u => u.size) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]; omega

private theorem tableSize_update_none {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (t : FibTree κ α) (hi : tbl i = some t) :
    tableSize (Function.update tbl i none) + t.size = tableSize tbl := by
  unfold tableSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hi]
  have hrest : ∑ x ∈ Finset.univ.erase i, (match Function.update tbl i none x with
      | none => 0 | some u => u.size) =
      ∑ x ∈ Finset.univ.erase i, (match tbl x with | none => 0 | some u => u.size) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]; omega

private theorem tableMarked_update_some {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (hi : tbl i = none) (t : FibTree κ α) :
    tableMarked (Function.update tbl i (some t)) = tableMarked tbl + t.numMarked := by
  unfold tableMarked
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hi]
  have hrest : ∑ x ∈ Finset.univ.erase i, (match Function.update tbl i (some t) x with
      | none => 0 | some u => u.numMarked) =
      ∑ x ∈ Finset.univ.erase i, (match tbl x with | none => 0 | some u => u.numMarked) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]; omega

private theorem tableMarked_update_none {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (t : FibTree κ α) (hi : tbl i = some t) :
    tableMarked (Function.update tbl i none) + t.numMarked = tableMarked tbl := by
  unfold tableMarked
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hi]
  have hrest : ∑ x ∈ Finset.univ.erase i, (match Function.update tbl i none x with
      | none => 0 | some u => u.numMarked) =
      ∑ x ∈ Finset.univ.erase i, (match tbl x with | none => 0 | some u => u.numMarked) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest]; omega

private theorem filterMap_update_perm {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (l : List (Fin D)) (hn : l.Nodup) (hmem : i ∈ l) :
    ∀ (t : FibTree κ α),
      (tbl i = none → (l.filterMap (Function.update tbl i (some t))).Perm (t :: l.filterMap tbl)) ∧
      (tbl i = some t → (l.filterMap tbl).Perm (t :: l.filterMap (Function.update tbl i none))) := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    intro t
    have ⟨han, hnr⟩ := List.nodup_cons.mp hn
    by_cases hai : a = i
    · subst hai
      have hrest_eq : ∀ (v : Option (FibTree κ α)),
          rest.filterMap (Function.update tbl a v) = rest.filterMap tbl := fun v => by
        refine List.filterMap_congr fun x hx => ?_
        have hne : x ≠ a := fun h => han (h ▸ hx)
        exact Function.update_of_ne hne v tbl
      constructor
      · intro hi; simp [List.filterMap_cons, Function.update_self, hi, hrest_eq]
      · intro hi; simp [List.filterMap_cons, Function.update_self, hi, hrest_eq]
    · have him : i ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hai)
      obtain ⟨ih1, ih2⟩ := ih hnr him t
      constructor
      · intro hi
        simp only [List.filterMap_cons, Function.update_of_ne hai]
        cases tbl a with
        | none => exact ih1 hi
        | some u => exact (List.Perm.cons u (ih1 hi)).trans (List.Perm.swap t u _)
      · intro hi
        simp only [List.filterMap_cons, Function.update_of_ne hai]
        cases tbl a with
        | none => exact ih2 hi
        | some u => exact (List.Perm.cons u (ih2 hi)).trans (List.Perm.swap t u _)

private theorem tableTrees_update_some_perm {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (hi : tbl i = none) (t : FibTree κ α) :
    (tableTrees (Function.update tbl i (some t))).Perm (t :: tableTrees tbl) :=
  (filterMap_update_perm tbl i (List.finRange D) (List.nodup_finRange D) (List.mem_finRange i) t).1 hi

private theorem tableTrees_update_none_perm {D : ℕ} (tbl : Fin D → Option (FibTree κ α))
    (i : Fin D) (t : FibTree κ α) (hi : tbl i = some t) :
    (tableTrees tbl).Perm (t :: tableTrees (Function.update tbl i none)) :=
  (filterMap_update_perm tbl i (List.finRange D) (List.nodup_finRange D) (List.mem_finRange i) t).2 hi

/-- Insert a root tree `t` into the degree-indexed consolidation table, repeatedly
linking colliding roots of equal degree. -/
def insertTable [LinearOrder κ] (cmp : KeyCmp κ) (D : ℕ) :
    ℕ → (Fin D → Option (FibTree κ α)) → FibTree κ α → Comp (Fin D → Option (FibTree κ α))
  | 0, tbl, _ => Comp.pure tbl
  | fuel + 1, tbl, t =>
    if h : t.degree < D then
      let idx : Fin D := ⟨t.degree, h⟩
      Comp.bind (Comp.emit .arrayRead (tbl idx)) fun slot =>
        match slot with
        | none =>
          Comp.emit .arrayWrite (Function.update tbl idx (some t))
        | some t' =>
          Comp.bind (Comp.emit .arrayWrite (Function.update tbl idx none)) fun tbl' =>
            Comp.bind (FibTree.link cmp t t') fun linked =>
              insertTable cmp D fuel tbl' linked
    else Comp.pure tbl

theorem insertTable_spec [LinearOrder κ] (cmp : KeyCmp κ) {s D : ℕ}
    (hD : D = 3 + 2 * Nat.clog 2 (s + 1)) :
    ∀ (fuel : ℕ) (tbl : Fin D → Option (FibTree κ α)) (t : FibTree κ α),
      TableValid tbl → t.Valid → t.HeapOrdered → t.marked = false →
      tableSize tbl + t.size ≤ s → D - t.degree ≤ fuel →
      let res := insertTable cmp D fuel tbl t
      TableValid res.val ∧
      tableSize res.val = tableSize tbl + t.size ∧
      tableMarked res.val ≤ tableMarked tbl + t.numMarked ∧
      (FibTree.entriesList (tableTrees res.val)).Perm
        (t.entries ++ FibTree.entriesList (tableTrees tbl)) ∧
      res.cost + (cmp.costBound + 3) * tableOcc res.val ≤
        (cmp.costBound + 3) * tableOcc tbl + potWeight cmp := by
  intro fuel
  induction fuel with
  | zero =>
    intro tbl t _ htv _ _ hsz hfuel
    have hlt : t.degree < D := hD ▸ FibTree.degree_lt_bound t htv (by omega)
    omega
  | succ fuel ih =>
    intro tbl t htbl htv hth htm hsz hfuel
    have hlt : t.degree < D := hD ▸ FibTree.degree_lt_bound t htv (by omega)
    let idx : Fin D := ⟨t.degree, hlt⟩
    unfold insertTable
    simp only [hlt, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    cases hslot : tbl idx with
    | none =>
      simp only [Comp.emit_val, Comp.emit_cost]
      refine ⟨?_, tableSize_update_some tbl idx hslot t,
        le_of_eq (tableMarked_update_some tbl idx hslot t), ?_, ?_⟩
      · intro i u hu
        by_cases hi : i = idx
        · subst hi; rw [Function.update_self] at hu; cases hu
          exact ⟨htv, hth, htm, rfl⟩
        · rw [Function.update_of_ne hi] at hu
          exact htbl i u hu
      · exact entriesList_perm (tableTrees_update_some_perm tbl idx hslot t)
      · rw [tableOcc_update_some tbl idx hslot t]; unfold potWeight; nlinarith
    | some t' =>
      obtain ⟨ht'v, ht'h, ht'm, ht'deg⟩ := htbl idx t' hslot
      have hdeg_eq : t.degree = t'.degree := ht'deg.symm
      let tbl' := Function.update tbl idx none
      let linkedComp := FibTree.link cmp t t'
      let linked := linkedComp.val
      have htbl'_v : TableValid tbl' := fun i u hu => by
        by_cases hi : i = idx
        · subst hi; simp [tbl'] at hu
        · dsimp only [tbl'] at hu; rw [Function.update_of_ne hi] at hu; exact htbl i u hu
      have hlv : linked.Valid := FibTree.link_valid cmp htv ht'v hdeg_eq
      have hlh : linked.HeapOrdered := FibTree.link_heapOrdered cmp hth ht'h
      have hlm : linked.marked = false := FibTree.link_marked cmp t t'
      have hldeg : linked.degree = t.degree + 1 := FibTree.link_degree cmp hdeg_eq
      have hlsz : linked.size = t.size + t'.size := FibTree.link_size cmp t t'
      have hts_eq : tableSize tbl' + linked.size = tableSize tbl + t.size := by
        have h1 := tableSize_update_none tbl idx t' hslot
        change tableSize tbl' + t'.size = tableSize tbl at h1
        omega
      have htm_le : tableMarked tbl' + linked.numMarked ≤ tableMarked tbl + t.numMarked := by
        have h1 := tableMarked_update_none tbl idx t' hslot
        have h2 := FibTree.link_numMarked_le cmp t t'
        change tableMarked tbl' + t'.numMarked = tableMarked tbl at h1
        change linked.numMarked ≤ t.numMarked + t'.numMarked at h2
        omega
      have hocc_eq : tableOcc tbl' + 1 = tableOcc tbl := tableOcc_update_none tbl idx t' hslot
      have hih := ih tbl' linked htbl'_v hlv hlh hlm (by omega) (by omega)
      obtain ⟨hv', hsz', hmk', hent', hcost'⟩ := hih
      refine ⟨hv',
        by simp only [Comp.bind_val', Comp.emit_val]; change tableSize (insertTable cmp D fuel tbl' linked).val = _; omega,
        by simp only [Comp.bind_val', Comp.emit_val]; change tableMarked (insertTable cmp D fuel tbl' linked).val ≤ _; omega, ?_, ?_⟩
      · have hlp := FibTree.link_entries_perm cmp t t'
        have htp := entriesList_perm (tableTrees_update_none_perm tbl idx t' hslot)
        have s1 := hent'.trans (List.Perm.append_right _ hlp)
        rw [List.append_assoc] at s1
        exact s1.trans (List.Perm.append_left _ htp.symm)
      · have hlc := FibTree.link_cost cmp t t'
        simp only [Comp.bind_cost', Comp.emit_cost, Comp.bind_val', Comp.emit_val]
        change 1 + (1 + (linkedComp.cost + (insertTable cmp D fuel tbl' linked).cost)) +
          (cmp.costBound + 3) * tableOcc (insertTable cmp D fuel tbl' linked).val ≤ _
        nlinarith

/-- Fold `insertTable` across a list of unmarked root trees. -/
def consolidateList [LinearOrder κ] (cmp : KeyCmp κ) (D : ℕ)
    (tbl : Fin D → Option (FibTree κ α)) : List (FibTree κ α) → Comp (Fin D → Option (FibTree κ α))
  | [] => Comp.pure tbl
  | t :: ts =>
    Comp.bind (insertTable cmp D D tbl t) fun tbl' =>
      consolidateList cmp D tbl' ts

theorem consolidateList_spec [LinearOrder κ] (cmp : KeyCmp κ) {s D : ℕ}
    (hD : D = 3 + 2 * Nat.clog 2 (s + 1)) :
    ∀ (ts : List (FibTree κ α)) (tbl : Fin D → Option (FibTree κ α)),
      TableValid tbl →
      (∀ t ∈ ts, t.Valid ∧ t.HeapOrdered ∧ t.marked = false) →
      tableSize tbl + FibTree.sizeList ts ≤ s →
      let res := consolidateList cmp D tbl ts
      TableValid res.val ∧
      tableSize res.val = tableSize tbl + FibTree.sizeList ts ∧
      tableMarked res.val ≤ tableMarked tbl + FibTree.numMarkedList ts ∧
      (FibTree.entriesList (tableTrees res.val)).Perm
        (FibTree.entriesList ts ++ FibTree.entriesList (tableTrees tbl)) ∧
      res.cost + (cmp.costBound + 3) * tableOcc res.val ≤
        (cmp.costBound + 3) * tableOcc tbl + potWeight cmp * ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro tbl htbl _ _
    exact ⟨htbl, by simp [consolidateList, FibTree.sizeList],
      by simp [consolidateList, FibTree.numMarkedList],
      by simp [consolidateList, FibTree.entriesList],
      by simp [consolidateList]⟩
  | cons t ts ih =>
    intro tbl htbl hts hsz
    have ⟨htv, hth, htm⟩ := hts t (by simp)
    have hts' : ∀ u ∈ ts, u.Valid ∧ u.HeapOrdered ∧ u.marked = false :=
      fun u hu => hts u (by simp [hu])
    have hsz1 : tableSize tbl + t.size ≤ s := by simp [FibTree.sizeList] at hsz; omega
    obtain ⟨hv1, hsz1', hmk1, hent1, hcost1⟩ :=
      insertTable_spec cmp hD D tbl t htbl htv hth htm hsz1 (Nat.sub_le D t.degree)
    set tbl1 := (insertTable cmp D D tbl t).val
    have hsz2 : tableSize tbl1 + FibTree.sizeList ts ≤ s := by
      simp [FibTree.sizeList] at hsz; omega
    obtain ⟨hv2, hsz2', hmk2, hent2, hcost2⟩ := ih tbl1 hv1 hts' hsz2
    refine ⟨hv2, ?_, ?_, ?_, ?_⟩
    · simp only [consolidateList, Comp.bind_val', FibTree.sizeList]
      change tableSize (consolidateList cmp D tbl1 ts).val = tableSize tbl + (t.size + FibTree.sizeList ts)
      omega
    · simp only [consolidateList, Comp.bind_val', FibTree.numMarkedList]
      change tableMarked (consolidateList cmp D tbl1 ts).val ≤ tableMarked tbl + (t.numMarked + FibTree.numMarkedList ts)
      omega
    · simp only [consolidateList, Comp.bind_val', FibTree.entriesList]
      have s1 := hent2.trans (List.Perm.append_left _ hent1)
      have s2 : (FibTree.entriesList ts ++ (t.entries ++ FibTree.entriesList (tableTrees tbl))).Perm
          ((t.entries ++ FibTree.entriesList ts) ++ FibTree.entriesList (tableTrees tbl)) := by
        rw [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      exact s1.trans s2
    · simp only [consolidateList, Comp.bind_cost', Comp.bind_val', List.length_cons]
      nlinarith

/-- Collect all trees from the degree table into a `MinAtHead` root list in `O(D)` time. -/
def collectTable [LinearOrder κ] (cmp : KeyCmp κ) {D : ℕ}
    (tbl : Fin D → Option (FibTree κ α)) : List (Fin D) → List (FibTree κ α) → Comp (List (FibTree κ α))
  | [], acc => Comp.pure acc
  | i :: is, acc =>
    Comp.bind (Comp.emit .arrayRead (tbl i)) fun slot =>
      match slot with
      | none => collectTable cmp tbl is acc
      | some t =>
        Comp.bind (insertRoot cmp t acc) fun acc' =>
          collectTable cmp tbl is acc'

theorem collectTable_spec [LinearOrder κ] (cmp : KeyCmp κ) {D : ℕ}
    (tbl : Fin D → Option (FibTree κ α)) (l : List (Fin D)) :
    ∀ acc, MinAtHead acc →
      let res := collectTable cmp tbl l acc
      res.val.Perm (l.filterMap tbl ++ acc) ∧
      MinAtHead res.val ∧
      res.cost ≤ l.length * (cmp.costBound + 2) := by
  induction l with
  | nil =>
    intro acc hm
    exact ⟨List.Perm.refl _, hm, by simp [collectTable]⟩
  | cons i is ih =>
    intro acc hm
    unfold collectTable
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.filterMap_cons,
      List.length_cons]
    cases hslot : tbl i with
    | none =>
      obtain ⟨hp, hm', hc⟩ := ih acc hm
      exact ⟨hp, hm', by nlinarith⟩
    | some t =>
      dsimp only
      simp only [Comp.bind_val', Comp.bind_cost', List.cons_append]
      have hm1 := insertRoot_minAtHead cmp t hm
      have hp1 := insertRoot_perm cmp t acc
      have hc1 := insertRoot_cost cmp t acc
      obtain ⟨hp2, hm2, hc2⟩ := ih (insertRoot cmp t acc).val hm1
      refine ⟨?_, hm2, by nlinarith⟩
      exact (hp2.trans (List.Perm.append_left _ hp1)).trans List.perm_middle

private theorem tableTrees_length_eq_occ {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) :
    (tableTrees tbl).length = tableOcc tbl := by
  unfold tableTrees tableOcc
  have h : ∀ l : List (Fin D), l.Nodup →
      (l.filterMap tbl).length = (l.toFinset.filter fun i => (tbl i).isSome).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hn
      have ⟨han, hnr⟩ := List.nodup_cons.mp hn
      rw [List.filterMap_cons, List.toFinset_cons, Finset.filter_insert]
      cases hta : tbl a with
      | none => simp [ih hnr]
      | some t =>
        simp only [Option.isSome_some, ↓reduceIte, List.length_cons]
        rw [Finset.card_insert_of_notMem (by simp [han]), ih hnr]
  rw [h (List.finRange D) (List.nodup_finRange D)]
  congr 1; ext i; simp

private theorem tableTrees_numMarked_eq {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) :
    FibTree.numMarkedList (tableTrees tbl) = tableMarked tbl := by
  unfold tableTrees tableMarked
  have h : ∀ l : List (Fin D), l.Nodup →
      FibTree.numMarkedList (l.filterMap tbl) =
        ∑ i ∈ l.toFinset, match tbl i with | none => 0 | some t => t.numMarked := by
    intro l
    induction l with
    | nil => intro _; simp [FibTree.numMarkedList]
    | cons a rest ih =>
      intro hn
      have ⟨han, hnr⟩ := List.nodup_cons.mp hn
      rw [List.filterMap_cons, List.toFinset_cons, Finset.sum_insert (by simp [han])]
      cases hta : tbl a with
      | none => simp [ih hnr]
      | some t => simp [FibTree.numMarkedList, ih hnr]
  rw [h (List.finRange D) (List.nodup_finRange D)]
  congr 1; ext i; simp

private theorem tableTrees_size_eq {D : ℕ} (tbl : Fin D → Option (FibTree κ α)) :
    FibTree.sizeList (tableTrees tbl) = tableSize tbl := by
  unfold tableTrees tableSize
  have h : ∀ l : List (Fin D), l.Nodup →
      FibTree.sizeList (l.filterMap tbl) =
        ∑ i ∈ l.toFinset, match tbl i with | none => 0 | some t => t.size := by
    intro l
    induction l with
    | nil => intro _; simp [FibTree.sizeList]
    | cons a rest ih =>
      intro hn
      have ⟨han, hnr⟩ := List.nodup_cons.mp hn
      rw [List.filterMap_cons, List.toFinset_cons, Finset.sum_insert (by simp [han])]
      cases hta : tbl a with
      | none => simp [ih hnr]
      | some t => simp [FibTree.sizeList, ih hnr]
  rw [h (List.finRange D) (List.nodup_finRange D)]
  congr 1; ext i; simp

/-- Extract the minimum-key entry from a Fibonacci heap and consolidate the remaining roots
using a degree-indexed array of size `3 + 2 * Nat.clog 2 (H.size + 1)`. -/
def extractMin [LinearOrder κ] (cmp : KeyCmp κ) (H : FibHeap κ α) :
    Comp (Option (κ × α × FibHeap κ α)) :=
  match H.roots with
  | [] => Comp.pure none
  | r :: rs =>
    let D := 3 + 2 * Nat.clog 2 (H.size + 1)
    Comp.bind (unmarkList r.children) fun promoted =>
      Comp.bind (Comp.emitN .arrayWrite D (fun _ : Fin D => (none : Option (FibTree κ α)))) fun tbl0 =>
        Comp.bind (consolidateList cmp D tbl0 (promoted ++ rs)) fun tbl1 =>
          Comp.bind (collectTable cmp tbl1 (List.finRange D) []) fun roots' =>
            Comp.pure (some (r.key, r.val, ⟨roots'⟩))

/-- Full specification + Lemma 3.3 amortized cost bound for `extractMin`:
on a nonempty valid Fibonacci heap of size `s`, `extractMin` returns a minimum-key
entry `(k, v)` and valid heap `H'` of size `s - 1` with amortized cost
`O(1 + Nat.clog 2 (s + 1))`. -/
theorem extractMin_spec [LinearOrder κ] (cmp : KeyCmp κ) {H : FibHeap κ α}
    (hv : H.Valid) (hne : H.roots ≠ []) :
    ∃ k v H',
      (H.extractMin cmp).val = some (k, v, H') ∧
      H'.Valid ∧
      H'.size + 1 = H.size ∧
      H.entries.Perm ((k, v) :: H'.entries) ∧
      (∀ p ∈ H.entries, k ≤ p.1) ∧
      (H.extractMin cmp).cost + potWeight cmp * H'.potential ≤
        potWeight cmp * H.potential + (6 * cmp.costBound + 33) * (1 + Nat.clog 2 (H.size + 1)) := by
  cases hroots : H.roots with
  | nil => exact absurd hroots hne
  | cons r rs =>
    let s := H.size
    let D := 3 + 2 * Nat.clog 2 (s + 1)
    have hr_v : r.Valid := hv.trees_valid r (by simp [hroots])
    have hr_h : r.HeapOrdered := hv.trees_heap r (by simp [hroots])
    have hr_m : r.marked = false := hv.roots_unmarked r (by simp [hroots])
    have hrs_v : ∀ x ∈ rs, x.Valid := fun x hx => hv.trees_valid x (by simp [hroots, hx])
    have hrs_h : ∀ x ∈ rs, x.HeapOrdered := fun x hx => hv.trees_heap x (by simp [hroots, hx])
    have hrs_m : ∀ x ∈ rs, x.marked = false := fun x hx => hv.roots_unmarked x (by simp [hroots, hx])
    have hmin : ∀ x ∈ rs, r.key ≤ x.key := by
      have hm := hv.min_head; rw [hroots] at hm; exact hm
    have hprom_props : ∀ x ∈ (unmarkList r.children).val,
        x.Valid ∧ x.HeapOrdered ∧ x.marked = false := by
      cases r with | node rk rv rm rcs => exact unmarkList_props hr_v hr_h
    let ts := (unmarkList r.children).val ++ rs
    have hts_props : ∀ x ∈ ts, x.Valid ∧ x.HeapOrdered ∧ x.marked = false := by
      intro x hx
      simp only [ts, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hprom_props x hx
      · exact ⟨hrs_v x hx, hrs_h x hx, hrs_m x hx⟩
    have hts_sz : FibTree.sizeList ts + 1 = s := by
      simp only [ts, FibTree.sizeList_append, unmarkList_size, s, size, hroots, FibTree.sizeList]
      cases r; simp [FibTree.size, FibTree.children]; omega
    have hts_mk : FibTree.numMarkedList ts ≤ H.numMarked := by
      simp only [ts, FibTree.numMarkedList_append, numMarked, hroots, FibTree.numMarkedList]
      have h1 := unmarkList_numMarked_le r.children
      have h2 : FibTree.numMarkedList r.children ≤ r.numMarked := by
        cases r; simp [FibTree.numMarked, FibTree.children]
      omega
    let tbl0 : Fin D → Option (FibTree κ α) := fun _ => none
    have htbl0_v : TableValid tbl0 := fun _ _ h => by cases h
    have htbl0_sz : tableSize tbl0 = 0 := by simp [tableSize, tbl0]
    have htbl0_mk : tableMarked tbl0 = 0 := by simp [tableMarked, tbl0]
    have htbl0_occ : tableOcc tbl0 = 0 := by simp [tableOcc, tbl0]
    have htbl0_trees : tableTrees tbl0 = [] := by
      unfold tableTrees tbl0; simp
    obtain ⟨htbl1_v, htbl1_sz, htbl1_mk, htbl1_ent, htbl1_cost⟩ :=
      consolidateList_spec cmp (s := s) (D := D) rfl ts tbl0 htbl0_v hts_props (by omega)
    set tbl1 := (consolidateList cmp D tbl0 ts).val
    obtain ⟨hcol_perm, hcol_min, hcol_cost⟩ :=
      collectTable_spec cmp tbl1 (List.finRange D) [] trivial
    set roots' := (collectTable cmp tbl1 (List.finRange D) []).val
    have hcol_perm' : roots'.Perm (tableTrees tbl1) := by simpa [tableTrees] using hcol_perm
    refine ⟨r.key, r.val, ⟨roots'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [extractMin, hroots, tbl1, tbl0, ts, roots', D, s]
    · refine ⟨?_, ?_, ?_, hcol_min⟩
      · intro x hx
        have hm := hcol_perm'.mem_iff.mp hx
        simp only [tableTrees, List.mem_filterMap] at hm
        obtain ⟨i, _, hi⟩ := hm
        exact (htbl1_v i x hi).1
      · intro x hx
        have hm := hcol_perm'.mem_iff.mp hx
        simp only [tableTrees, List.mem_filterMap] at hm
        obtain ⟨i, _, hi⟩ := hm
        exact (htbl1_v i x hi).2.1
      · intro x hx
        have hm := hcol_perm'.mem_iff.mp hx
        simp only [tableTrees, List.mem_filterMap] at hm
        obtain ⟨i, _, hi⟩ := hm
        exact (htbl1_v i x hi).2.2.1
    · change FibTree.sizeList roots' + 1 = s
      rw [sizeList_perm hcol_perm', tableTrees_size_eq, htbl1_sz, htbl0_sz, zero_add]
      exact hts_sz
    · change (FibTree.entriesList H.roots).Perm ((r.key, r.val) :: FibTree.entriesList roots')
      rw [hroots]
      have hp1 : (FibTree.entriesList roots').Perm (FibTree.entriesList ts) := by
        have s1 := (entriesList_perm hcol_perm').trans htbl1_ent
        simpa [htbl0_trees, FibTree.entriesList] using s1
      have hp2 : FibTree.entriesList (r :: rs) = (r.key, r.val) :: FibTree.entriesList ts := by
        cases r with | node rk rv rm rcs =>
        simp [FibTree.entriesList, FibTree.entries, ts, unmarkList_entries, FibTree.children,
          FibTree.key, FibTree.val]
      rw [hp2]
      exact List.Perm.cons _ hp1.symm
    · intro p hp
      change p ∈ FibTree.entriesList H.roots at hp
      rw [hroots] at hp; simp only [FibTree.entriesList, List.mem_append] at hp
      rcases hp with hpr | hprs
      · exact FibTree.key_le_of_mem_entries r hr_h p hpr
      · have hex : ∀ (l : List (FibTree κ α)), p ∈ FibTree.entriesList l → ∃ x ∈ l, p ∈ x.entries := by
          intro l
          induction l with
          | nil => intro h; simp [FibTree.entriesList] at h
          | cons a rest ih =>
            intro h; simp only [FibTree.entriesList, List.mem_append] at h
            rcases h with ha | hr
            · exact ⟨a, by simp, ha⟩
            · obtain ⟨x, hx, hpx⟩ := ih hr
              exact ⟨x, by simp [hx], hpx⟩
        obtain ⟨x, hx, hpx⟩ := hex rs hprs
        exact le_trans (hmin x hx) (FibTree.key_le_of_mem_entries x (hrs_h x hx) p hpx)
    · -- Amortized cost bound
      have hr_deg : r.degree < D := by
        have hrsz : r.size ≤ s := by
          simp only [s, size, hroots, FibTree.sizeList]; omega
        exact FibTree.degree_lt_bound r hr_v hrsz
      have hlen_r : (⟨roots'⟩ : FibHeap κ α).numRoots = tableOcc tbl1 := by
        change roots'.length = tableOcc tbl1
        rw [hcol_perm'.length_eq, tableTrees_length_eq_occ]
      have hmk_r : (⟨roots'⟩ : FibHeap κ α).numMarked = tableMarked tbl1 := by
        change FibTree.numMarkedList roots' = tableMarked tbl1
        rw [numMarkedList_perm hcol_perm', tableTrees_numMarked_eq]
      have hocc_le : tableOcc tbl1 ≤ D := tableOcc_le tbl1
      have hts_len : ts.length = r.degree + rs.length := by
        simp [ts, unmarkList_length, FibTree.degree]
      have hnumH : H.numRoots = rs.length + 1 := by simp [numRoots, hroots]
      have hunm_cost : (unmarkList r.children).cost = r.degree := unmarkList_cost r.children
      have hcol_cost' : (collectTable cmp tbl1 (List.finRange D) []).cost ≤ D * (cmp.costBound + 2) := by
        simpa [List.length_finRange] using hcol_cost
      have htot_cost : (H.extractMin cmp).cost =
          (unmarkList r.children).cost + D +
          (consolidateList cmp D tbl0 ts).cost +
          (collectTable cmp tbl1 (List.finRange D) []).cost := by
        simp [extractMin, hroots, D, s, tbl0, ts, tbl1]
        omega
      have hD_le : D ≤ 3 * (1 + Nat.clog 2 (H.size + 1)) := by dsimp [D, s]; omega
      rw [htot_cost]
      simp only [potential, hlen_r, hmk_r, potWeight] at htbl1_cost ⊢
      rw [htbl0_occ, Nat.mul_zero, zero_add] at htbl1_cost
      rw [htbl0_mk, zero_add] at htbl1_mk
      nlinarith

end FibHeap


end SSSP.Primitives
