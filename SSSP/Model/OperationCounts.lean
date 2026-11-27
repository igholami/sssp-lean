import SSSP.Model.CostModel

/-! Formal per-operation accounting for implemented comparison--addition routines.
These counts refine the trace cost model. A count is a statement about the
implementation's trace; an arbitrary budget emission does not establish that
the emitted operations compute its value. The operation audit must check the
implemented data flow and each charged primitive operation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Model

def allOperations : List Op :=
  [.realAdd, .realCompare, .realCopy, .realZero, .realInf,
   .wordAdd, .wordSub, .wordCmp, .wordShift, .wordBit,
   .arrayRead, .arrayWrite, .branch, .call, .randWord]

namespace Comp
variable {α β : Type}

def operationCount (op : Op) (run : Comp α) : ℕ := run.trace.count op

@[simp] theorem operationCount_pure (op : Op) (value : α) :
    operationCount op (Comp.pure value) = 0 := rfl

@[simp] theorem operationCount_bind (op : Op) (run : Comp α) (next : α → Comp β) :
    operationCount op (Comp.bind run next) =
      operationCount op run + operationCount op (next run.val) := by
  exact List.count_append

@[simp] theorem operationCount_emit (op tag : Op) (value : α) :
    operationCount op (Comp.emit tag value) = if op = tag then 1 else 0 := by
  by_cases h : op = tag
  · subst tag; simp [operationCount, Comp.emit]
  · simp only [operationCount, Comp.emit, List.count_cons, List.count_nil,
      beq_iff_eq, h, Ne.symm h, ↓reduceIte, Nat.zero_add]

@[simp] theorem operationCount_emitN (op tag : Op) (n : ℕ) (value : α) :
    operationCount op (Comp.emitN tag n value) = if op = tag then n else 0 := by
  change List.count op (List.replicate n tag) = _
  rw [List.count_replicate]
  by_cases h : op = tag
  · subst tag; simp
  · simp only [beq_iff_eq, h, Ne.symm h, ↓reduceIte]

@[simp] theorem operationCount_map (op : Op) (f : α → β) (run : Comp α) :
    operationCount op (Comp.map f run) = operationCount op run := rfl

theorem operationCount_le_cost (op : Op) (run : Comp α) :
    operationCount op run ≤ run.cost := List.count_le_length

theorem cost_eq_sum_operationCounts (run : Comp α) :
    run.cost = (allOperations.map (fun op => operationCount op run)).sum := by
  rcases run with ⟨value, trace⟩
  change trace.length = (allOperations.map (fun op => trace.count op)).sum
  induction trace with
  | nil => rfl
  | cons tag rest ih =>
    simp only [allOperations, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.count_cons] at ih ⊢
    cases tag <;> simp only [List.length_cons, beq_iff_eq, reduceCtorEq,
      ↓reduceIte, Nat.zero_add, Nat.add_zero] <;> omega

def additionCount (run : Comp α) : ℕ := operationCount .realAdd run
def comparisonCount (run : Comp α) : ℕ := operationCount .realCompare run
def copyCount (run : Comp α) : ℕ := operationCount .realCopy run

/-- Bounds refer to the counts of the supplied computation, not a replacement
trace manufactured from the desired bounds. -/
structure ArithmeticBound (run : Comp α) (additions comparisons : ℕ) : Prop where
  additions_le : additionCount run ≤ additions
  comparisons_le : comparisonCount run ≤ comparisons

theorem ArithmeticBound.bind {run : Comp α} {next : α → Comp β}
    {a c b d : ℕ} (first : ArithmeticBound run a c)
    (following : ∀ value, ArithmeticBound (next value) b d) :
    ArithmeticBound (Comp.bind run next) (a + b) (c + d) := by
  constructor
  · exact (operationCount_bind .realAdd run next).trans_le
      (Nat.add_le_add first.additions_le (following run.val).additions_le)
  · exact (operationCount_bind .realCompare run next).trans_le
      (Nat.add_le_add first.comparisons_le (following run.val).comparisons_le)

@[simp] theorem operationCount_realAdd (op : Op) (a b : ℝ) :
    operationCount op (realAdd a b) = if op = .realAdd then 1 else 0 :=
  operationCount_emit op .realAdd _

@[simp] theorem operationCount_realLe (op : Op) (a b : ℝ) :
    operationCount op (realLe a b) = if op = .realCompare then 1 else 0 :=
  operationCount_emit op .realCompare _

@[simp] theorem operationCount_bindProduced (op : Op) (run : Comp α)
    (next : (value : α) → run.val = value → Comp β) :
    operationCount op (Comp.bindProduced run next)=
      operationCount op run+operationCount op (next run.val rfl) :=by
  exact List.count_append

/-- All primitive counts of the recursive doubling implementation, including
its tests, decrements, dispatch and calls. -/
theorem operationCount_doubleReal (op : Op) (j : ℕ) (x : ℝ) :
    operationCount op (doubleReal j x) =
      (if op=.realAdd then j else 0)+
      (if op=.wordCmp then j+1 else 0)+
      (if op=.branch then j+1 else 0)+
      (if op=.wordSub then j else 0)+
      (if op=.call then j else 0) :=by
  induction j generalizing x with
  | zero =>rw [doubleReal];cases op <;> simp [operationCount_bindProduced,Comp.emit_val]
  | succ j ih =>
    rw [doubleReal]
    cases op <;> simp [operationCount_bind,operationCount_bindProduced,Comp.emit_val,ih] <;> omega

theorem doubleReal_arithmeticBound (j : ℕ) (x : ℝ) :
    ArithmeticBound (doubleReal j x) j 0 := by
  constructor <;> simp [additionCount, comparisonCount, operationCount_doubleReal]

end Comp
end SSSP.Model
