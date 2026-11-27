import SSSP.Primitives.CountedStorage
import SSSP.Model.ControlPrimitives

/-! Fixed-size scalar initialization for the registered SFM tables.
The reservation's fallback is never read; the explicit indexed-set loop writes
every cell before returning the array. There are no input replicate lists.
-/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

private def fillScalarSuffixReference {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ) :
    (remaining cursor : ℕ) → (out : Array α) → out.size = n →
      cursor + remaining = n → Comp (Array α)
  | 0, _, out, _, _ =>
      Comp.bind (Comp.emit .wordCmp false) fun test =>
      Comp.bind (Comp.emit .branch test) fun _ => Comp.pure out
  | remaining + 1, cursor, out, hsize, hbudget => by
      let test := Comp.emit .wordCmp true
      let dispatch := Comp.emit .branch test.val
      let address := Comp.emit .wordAdd (cursor + base)
      let offset := Comp.emit .wordSub (address.val - base)
      have hoffset : offset.val = cursor := Nat.add_sub_cancel cursor base
      have hi : offset.val < out.size := by rw [hoffset, hsize]; omega
      let written := Comp.emit .arrayWrite (out.set offset.val fill hi)
      let next := Comp.emit .wordAdd (cursor + 1)
      let fewer := Comp.emit .wordSub remaining
      let rest := fillScalarSuffixReference kind fill n base fewer.val next.val written.val
        (by change (out.set offset.val fill hi).size = n; simpa using hsize)
        (by change cursor + 1 + remaining = n; omega)
      exact {
        val := rest.val
        trace := test.trace ++ dispatch.trace ++ address.trace ++ offset.trace ++
          written.trace ++ next.trace ++ fewer.trace ++ [.call] ++ rest.trace }

private theorem fillScalarSuffixReference_size {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) :
    (fillScalarSuffixReference kind fill n base remaining cursor out hsize hbudget).val.size = n := by
  induction remaining generalizing cursor out with
  | zero => exact hsize
  | succ remaining ih =>
      simp only [fillScalarSuffixReference, Comp.emit_val]
      apply ih

private theorem fillScalarSuffixReference_at {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) (i : ℕ) (hi : i < n) :
    (fillScalarSuffixReference kind fill n base remaining cursor out hsize hbudget).val[i]'
      (by rw [fillScalarSuffixReference_size]; exact hi) =
      if before : i < cursor then out[i]'(by omega) else fill := by
  induction remaining generalizing cursor out with
  | zero =>
      have hbefore : i < cursor := by omega
      simp only [fillScalarSuffixReference, Comp.bind_val', Comp.emit_val, Comp.pure_val,
        hbefore, dite_true]
  | succ remaining ih =>
      simp only [fillScalarSuffixReference, Comp.emit_val]
      rw [ih]
      by_cases hbefore : i < cursor
      · have hnext : i < cursor + 1 := by omega
        have hne : cursor ≠ i := by omega
        simp only [hbefore, hnext, dite_true, Nat.add_sub_cancel,
          Array.getElem_set, hne, ite_false]
      · by_cases he : i = cursor
        · subst i
          simp only [Nat.lt_succ_self, dite_true, Nat.lt_irrefl, dite_false,
            Nat.add_sub_cancel, Array.getElem_set, ite_true]
        · have hnext : ¬ i < cursor + 1 := by omega
          simp only [hbefore, hnext, dite_false]

private theorem fillScalarSuffixReference_cost {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) :
    (fillScalarSuffixReference kind fill n base remaining cursor out hsize hbudget).cost =
      8 * remaining + 2 := by
  induction remaining generalizing cursor out with
  | zero => rfl
  | succ remaining ih =>
      simp only [fillScalarSuffixReference, Comp.cost, List.length_append, Comp.emit,
        List.length_cons, List.length_nil]
      have h := ih (cursor + 1)
        (out.set cursor fill (by rw [hsize]; omega))
        (by simpa only [Array.size_set] using hsize) (by omega)
      simp only [Comp.cost] at h
      simp only [Nat.add_sub_cancel]
      omega

/-- The runtime decision consumes the Boolean returned by the charged zero
comparison and branch; there is no preceding free Nat-pattern dispatch. -/
def fillScalarSuffixAt {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) : Comp (Array α) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun stop =>
    if halted : stop.val = true then Comp.pure out else by
      have positive : 0 < remaining := by
        apply Nat.pos_of_ne_zero
        intro zero
        apply halted
        simpa only [zero, decide_true] using stop.property
      let address := Comp.emit .wordAdd (cursor + base)
      let offset := Comp.emit .wordSub (address.val - base)
      have hoffset : offset.val = cursor := Nat.add_sub_cancel cursor base
      have hi : offset.val < out.size := by rw [hoffset,hsize]; omega
      let written := Comp.emit .arrayWrite (out.set offset.val fill hi)
      let next := Comp.emit .wordAdd (cursor + 1)
      let fewer := Comp.emit .wordSub (remaining - 1)
      let rest := fillScalarSuffixAt kind fill n base fewer.val next.val written.val
        (by change (out.set offset.val fill hi).size = n; simpa using hsize)
        (by change cursor + 1 + (remaining - 1) = n; omega)
      exact {
        val := rest.val
        trace := address.trace ++ offset.trace ++ written.trace ++ next.trace ++
          fewer.trace ++ [.call] ++ rest.trace }
termination_by remaining
decreasing_by simp only [Comp.emit_val]; omega

private theorem fillScalarSuffixAt_reference {α : Type} (kind : ScalarCell α) (fill : α)
    (n base remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) :
    fillScalarSuffixAt kind fill n base remaining cursor out hsize hbudget =
      fillScalarSuffixReference kind fill n base remaining cursor out hsize hbudget := by
  induction remaining generalizing cursor out with
  | zero =>
    rw [fillScalarSuffixAt]
    simp only [Comp.bind, Comp.wordZeroGuard_val, Comp.wordZeroGuard_trace,
      decide_true, dite_true, Comp.pure, fillScalarSuffixReference, Comp.emit,
      List.nil_append, List.append_nil, List.cons_append]
  | succ remaining ih =>
    rw [fillScalarSuffixAt]
    simp only [Comp.bind, Comp.wordZeroGuard_val, Comp.wordZeroGuard_trace,
      Nat.succ_ne_zero, decide_false, Bool.false_eq_true, dite_false,
      Comp.emit, Nat.add_sub_cancel, Nat.add_sub_cancel_right, Nat.succ_sub_one]
    rw [ih]
    simp only [fillScalarSuffixReference, Comp.emit, Nat.add_sub_cancel,
      List.append_assoc, List.nil_append, List.cons_append]

theorem fillScalarSuffixAt_size {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) :
    (fillScalarSuffixAt kind fill n base remaining cursor out hsize hbudget).val.size = n := by
  rw [fillScalarSuffixAt_reference]
  exact fillScalarSuffixReference_size _ _ _ _ _ _ _ _ _

theorem fillScalarSuffixAt_at {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) (i : ℕ) (hi : i < n) :
    (fillScalarSuffixAt kind fill n base remaining cursor out hsize hbudget).val[i]'
      (by rw [fillScalarSuffixAt_size]; exact hi) =
      if before : i < cursor then out[i]'(by omega) else fill := by
  simpa only [fillScalarSuffixAt_reference] using
    fillScalarSuffixReference_at kind fill n base remaining cursor out hsize hbudget i hi

theorem fillScalarSuffixAt_cost {α : Type} (kind : ScalarCell α) (fill : α) (n base : ℕ)
    (remaining cursor : ℕ) (out : Array α) (hsize : out.size = n)
    (hbudget : cursor + remaining = n) :
    (fillScalarSuffixAt kind fill n base remaining cursor out hsize hbudget).cost =
      8 * remaining + 2 := by
  rw [fillScalarSuffixAt_reference]
  exact fillScalarSuffixReference_cost _ _ _ _ _ _ _ _ _

/-- Fill an already reserved scalar block using its actual payload base.
The input cells are unread reservation denotations; the output is fully filled.
No reservation/header operation is repeated by this initializer. -/
def initializeReservedScalarTable {α : Type} (kind : ScalarCell α) (fill : α)
    (n base : ℕ) (cells : Array α) (hsize : cells.size = n) : Comp (Array α) := by
  let cursor := Comp.emit .wordAdd (0 + 0)
  let result := fillScalarSuffixAt kind fill n base n cursor.val cells hsize (by simp [cursor, Comp.emit_val])
  exact { val := result.val, trace := cursor.trace ++ [.call] ++ result.trace }

theorem initializeReservedScalarTable_size {α : Type} (kind : ScalarCell α) (fill : α)
    (n base : ℕ) (cells : Array α) (hsize : cells.size = n) :
    (initializeReservedScalarTable kind fill n base cells hsize).val.size = n :=
  fillScalarSuffixAt_size _ _ _ _ _ _ _ _ _

theorem initializeReservedScalarTable_at {α : Type} (kind : ScalarCell α) (fill : α)
    (n base : ℕ) (cells : Array α) (hsize : cells.size = n) (i : ℕ) (hi : i < n) :
    (initializeReservedScalarTable kind fill n base cells hsize).val[i]'
      (by rw [initializeReservedScalarTable_size]; exact hi) = fill := by
  simpa only [initializeReservedScalarTable, Comp.emit_val, Nat.zero_add,
    Nat.not_lt_zero, dite_false] using
    fillScalarSuffixAt_at kind fill n base n 0 cells hsize (by omega) i hi

theorem initializeReservedScalarTable_cost {α : Type} (kind : ScalarCell α) (fill : α)
    (n base : ℕ) (cells : Array α) (hsize : cells.size = n) :
    (initializeReservedScalarTable kind fill n base cells hsize).cost = 8 * n + 4 := by
  have hf := fillScalarSuffixAt_cost kind fill n base n 0 cells hsize (by omega)
  simp only [Comp.cost] at hf
  simp only [initializeReservedScalarTable, Comp.emit, Comp.cost, List.length_append,
    List.length_cons, List.length_nil, Nat.zero_add]
  omega

end SSSP.Primitives
