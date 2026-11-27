import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Comparison--Addition and Las Vegas Cost Model (Section 2)

Operation annotations and probability semantics for real-weighted graphs:
- Real registers are opaque values supporting `realAdd`, `realCompare`,
  `realCopy`, `realZero`, and `realInf`, each costing 1 unit of time.
- Combinatorial indices and counters use standard word operations
  (`wordAdd`, `wordSub`, `wordCmp`, `wordShift`, `wordBit`, `arrayRead`,
  `arrayWrite`, `branch`, `call`, `randWord`), each costing 1 unit of time.
- Deterministic computations `Comp α` record an explicit `trace : List Op`
  with `cost := trace.length`.
- Las Vegas computations `LVComp α := PMF (Comp α)` capture almost-sure
  termination (`∑' c, p c = 1`), exact correctness on every terminating run
  (`∀ c ∈ p.support, P c.val`), and exact expected running time
  `expectedCost p = ∑' c, p c * (c.cost : ENNReal)`.

Implemented algorithms carry their operation counts in `Comp`. Cost theorems
bound those implementations, and the audit checks that returned values consume
the computed data and that permitted operations are charged. Mathematical
constructions cannot be replaced by invented instruction budgets. External
algorithm assumptions must be explicit, attributed Lean axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Model

/-- Primitive unit-cost operations in the comparison--addition + word-RAM model. -/
inductive Op where
  | realAdd
  | realCompare
  | realCopy
  | realZero
  | realInf
  | wordAdd
  | wordSub
  | wordCmp
  | wordShift
  | wordBit
  | arrayRead
  | arrayWrite
  | branch
  | call
  | randWord
  deriving DecidableEq, Repr

/-- An instrumented deterministic computation. Implementation-level cost
proofs and the operation audit justify its annotations. -/
structure Comp (α : Type) where
  val : α
  trace : List Op

namespace Comp

variable {α β γ : Type}

/-- Total operation count of a deterministic computation. -/
def cost (c : Comp α) : ℕ := c.trace.length

def pure (a : α) : Comp α := ⟨a, []⟩

def bind (c : Comp α) (f : α → Comp β) : Comp β :=
  let next := f c.val
  ⟨next.val, c.trace ++ next.trace⟩

def map (f : α → β) (c : Comp α) : Comp β := ⟨f c.val, c.trace⟩

instance : Monad Comp where
  pure := pure
  bind := bind
  map := map

@[simp] theorem pure_val (a : α) : (Comp.pure a).val = a := rfl
@[simp] theorem pure_trace (a : α) : (Comp.pure a).trace = [] := rfl
@[simp] theorem pure_cost (a : α) : (Comp.pure a).cost = 0 := rfl

@[simp] theorem bind_val' (c : Comp α) (f : α → Comp β) :
    (Comp.bind c f).val = (f c.val).val := rfl

@[simp] theorem bind_trace' (c : Comp α) (f : α → Comp β) :
    (Comp.bind c f).trace = c.trace ++ (f c.val).trace := rfl

@[simp] theorem bind_cost' (c : Comp α) (f : α → Comp β) :
    (Comp.bind c f).cost = c.cost + (f c.val).cost := List.length_append

@[simp] theorem bind_val (c : Comp α) (f : α → Comp β) :
    (c >>= f).val = (f c.val).val := rfl

@[simp] theorem bind_trace (c : Comp α) (f : α → Comp β) :
    (c >>= f).trace = c.trace ++ (f c.val).trace := rfl

@[simp] theorem bind_cost (c : Comp α) (f : α → Comp β) :
    (c >>= f).cost = c.cost + (f c.val).cost := List.length_append

@[simp] theorem map_val (f : α → β) (c : Comp α) : (f <$> c).val = f c.val := rfl
@[simp] theorem map_cost (f : α → β) (c : Comp α) : (f <$> c).cost = c.cost := rfl

/-- Emit a single primitive operation costing 1 unit. -/
def emit (op : Op) (a : α) : Comp α := ⟨a, [op]⟩

/-- Emit `k` copies of a primitive operation. -/
def emitN (op : Op) (k : ℕ) (a : α) : Comp α := ⟨a, List.replicate k op⟩

@[simp] theorem emit_val (op : Op) (a : α) : (emit op a).val = a := rfl
@[simp] theorem emit_cost (op : Op) (a : α) : (emit op a).cost = 1 := rfl
@[simp] theorem emitN_val (op : Op) (k : ℕ) (a : α) : (emitN op k a).val = a := rfl
@[simp] theorem emitN_cost (op : Op) (k : ℕ) (a : α) : (emitN op k a).cost = k :=
  List.length_replicate

/-- Sequence a returned value with its erased provenance equality. This does
not add an operation: it is monadic sequencing, used to prove recursive progress
while the implementation consumes the value actually returned by the first run. -/
def bindProduced (run : Comp α) (next : (value : α) → run.val=value → Comp β) : Comp β :=
  let result := next run.val rfl
  ⟨result.val,run.trace++result.trace⟩

@[simp] theorem bindProduced_val (run : Comp α) (next : (value : α) → run.val=value → Comp β) :
    (bindProduced run next).val=(next run.val rfl).val :=rfl
@[simp] theorem bindProduced_cost (run : Comp α) (next : (value : α) → run.val=value → Comp β) :
    (bindProduced run next).cost=run.cost+(next run.val rfl).cost :=by
  exact List.length_append

@[simp] theorem emit_bindProduced_val (op : Op) (value : α)
    (next : (out : α) → (emit op value).val=out → Comp β) :
    (bindProduced (emit op value) next).val=(next value rfl).val := rfl

@[simp] theorem emit_bindProduced_cost (op : Op) (value : α)
    (next : (out : α) → (emit op value).val=out → Comp β) :
    (bindProduced (emit op value) next).cost=1+(next value rfl).cost := by
  simp [bindProduced,cost,emit,Nat.add_comm]

/-! ### Real-register comparison--addition primitives (unit cost) -/

noncomputable def realAdd (a b : ℝ) : Comp ℝ := emit .realAdd (a + b)

noncomputable def realLe (a b : ℝ) : Comp Bool :=
  emit .realCompare (@decide (a ≤ b) (Classical.propDecidable _))

noncomputable def realLt (a b : ℝ) : Comp Bool :=
  emit .realCompare (@decide (a < b) (Classical.propDecidable _))

noncomputable def realMin (a b : ℝ) : Comp ℝ :=
  bind (realLe a b) fun cmp =>
  bind (emit .branch cmp) fun selected =>
    if selected then emit .realCopy a else emit .realCopy b

noncomputable def realMax (a b : ℝ) : Comp ℝ :=
  bind (realLe a b) fun cmp =>
  bind (emit .branch cmp) fun selected =>
    if selected then emit .realCopy b else emit .realCopy a

/-- Repeated doubling with explicit fuel tests, dispatch, decrement and calls.
The mathematical power is used only in the value theorem below. -/
noncomputable def doubleReal (j : ℕ) (x : ℝ) : Comp ℝ :=
  bindProduced (emit .wordCmp (decide (j=0))) fun zero sameZero =>
  bindProduced (emit .branch zero) fun branch sameBranch =>
  if stopped : branch=true then pure x else
    have positive : j≠0 :=by
      intro zeroJ
      apply stopped
      rw [←sameBranch,←sameZero]
      change decide (j=0)=true
      exact decide_eq_true zeroJ
    bindProduced (emit .wordSub (j-1)) fun remaining sameRemaining =>
    bind (realAdd x x) fun doubled=>
    bind (emit .call ()) fun _=>doubleReal remaining doubled
termination_by j
decreasing_by simp_all only [emit_val];omega

@[simp] theorem realAdd_val (a b : ℝ) : (realAdd a b).val = a + b := rfl
@[simp] theorem realAdd_cost (a b : ℝ) : (realAdd a b).cost = 1 := rfl
@[simp] theorem realLe_cost (a b : ℝ) : (realLe a b).cost = 1 := rfl
@[simp] theorem realLt_cost (a b : ℝ) : (realLt a b).cost = 1 := rfl

theorem realMin_val (a b : ℝ) : (realMin a b).val = min a b := by
  unfold realMin realLe bind emit
  by_cases h : a ≤ b
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem realMin_cost (a b : ℝ) : (realMin a b).cost = 3 := by
  unfold realMin realLe bind emit cost
  by_cases h : a ≤ b <;> simp [h]

theorem realMax_val (a b : ℝ) : (realMax a b).val = max a b := by
  unfold realMax realLe bind emit
  by_cases h : a ≤ b
  · simp [h, max_eq_right h]
  · simp [h, max_eq_left (le_of_not_ge h)]

theorem realMax_cost (a b : ℝ) : (realMax a b).cost = 3 := by
  unfold realMax realLe bind emit cost
  by_cases h : a ≤ b <;> simp [h]

theorem doubleReal_val (j : ℕ) (x : ℝ) : (doubleReal j x).val = (2 : ℝ) ^ j * x := by
  induction j generalizing x with
  | zero =>rw [doubleReal];simp only [emit_bindProduced_val,emit_val,decide_true,↓reduceDIte,pure_val,pow_zero,one_mul]
  | succ j ih =>
    rw [doubleReal]
    simp only [emit_bindProduced_val,emit_val,Nat.add_one_ne_zero,decide_false,
      Bool.false_eq_true,↓reduceDIte,bind_val',realAdd_val,Nat.add_sub_cancel]
    rw [ih,pow_succ]
    ring

theorem doubleReal_cost (j : ℕ) (x : ℝ) : (doubleReal j x).cost = 5*j+2 := by
  induction j generalizing x with
  | zero =>rw [doubleReal];simp only [emit_bindProduced_cost,emit_val,emit_cost,decide_true,↓reduceDIte,pure_cost]
  | succ j ih =>
    rw [doubleReal]
    simp only [emit_bindProduced_cost,emit_val,emit_cost,Nat.add_one_ne_zero,decide_false,
      Bool.false_eq_true,↓reduceDIte,bind_cost',realAdd_cost,Nat.add_sub_cancel,ih]
    omega

/-- Signed real value stored as a pair `(pos, neg)` representing `pos - neg`
with `pos, neg ≥ 0` (Section 2). -/
abbrev SignedReal := ℝ × ℝ

def SignedReal.val (s : SignedReal) : ℝ := s.1 - s.2

noncomputable def signedAdd (a b : SignedReal) : Comp SignedReal :=
  bind (realAdd a.1 b.1) fun p =>
    bind (realAdd a.2 b.2) fun q => Comp.pure (p, q)

noncomputable def signedNeg (a : SignedReal) : Comp SignedReal :=
  bind (emit .realCopy a.2) fun p =>
    bind (emit .realCopy a.1) fun q => Comp.pure (p, q)

noncomputable def signedLe (a b : SignedReal) : Comp Bool :=
  bind (realAdd a.1 b.2) fun lhs =>
    bind (realAdd b.1 a.2) fun rhs => realLe lhs rhs

theorem signedAdd_val (a b : SignedReal) : (signedAdd a b).val.val = a.val + b.val := by
  simp [signedAdd, bind, Comp.pure, realAdd, emit, SignedReal.val]; ring

theorem signedAdd_cost (a b : SignedReal) : (signedAdd a b).cost = 2 := rfl

theorem signedLe_val (a b : SignedReal) :
    (signedLe a b).val = true ↔ a.val ≤ b.val := by
  unfold signedLe realAdd realLe emit SignedReal.val
  simp only [bind_val', decide_eq_true_eq]
  constructor <;> intro h <;> linarith

theorem signedLe_cost (a b : SignedReal) : (signedLe a b).cost = 3 := rfl

/-- A list fold with explicit constructor dispatch, payload/link reads and
callback/recursive invocation. Values supplied to the callback are handles or
already represented values; the callback accounts for its own field accesses. -/
def foldlM (f : β → α → Comp β) : β → List α → Comp β
  | acc, [] => bind (emit .branch ([] : List α)) fun _ => pure acc
  | acc, a :: rest =>
      bind (emit .branch (a::rest)) fun _ =>
      bind (emit .arrayRead a) fun item =>
      bindProduced (emit .arrayRead rest) fun tail _ =>
      bind (emit .call ()) fun _ =>
      bind (f acc item) fun next =>
      bind (emit .call ()) fun _ => foldlM f next tail
termination_by _ xs => xs.length
decreasing_by all_goals (try simp_all only [emit_val]); simp_all

theorem foldlM_cost_le (f : β → α → Comp β) (B : ℕ)
    (hB : ∀ acc a, (f acc a).cost ≤ B) (acc : β) (l : List α) :
    (foldlM f acc l).cost ≤ (B+5)*l.length+1 := by
  induction l generalizing acc with
  | nil => simp [foldlM,bind_cost',emit_cost]
  | cons a rest ih =>
    simp only [foldlM,bind_cost',emit_bindProduced_cost,emit_cost,emit_val,List.length_cons]
    have h1 := hB acc a
    have h2 := ih (f acc a).val
    nlinarith

/-- Counted binary search: fuel and bounds tests, address arithmetic,
callback calls, dispatch and recursive calls all contribute to the trace. -/
noncomputable def binarySearchAux (step : ℕ → Comp Bool) : ℕ → ℕ → ℕ → Comp ℕ
  | 0, lo, _ => bind (emit .wordCmp true) fun stop =>
      bind (emit .branch stop) fun _ => pure lo
  | fuel + 1, lo, hi =>
    bind (emit .wordCmp false) fun live =>
    bind (emit .branch live) fun _ =>
    bind (emit .wordCmp (decide (hi ≤ lo))) fun done =>
    bind (emit .branch done) fun done =>
      if done then pure lo
      else
        bind (emit .wordAdd (lo+hi)) fun total =>
        bind (emit .wordShift (total/2)) fun mid =>
        bind (emit .call ()) fun _ =>
        bind (step mid) fun ok =>
        bind (emit .branch ok) fun choose =>
        bindProduced (emit .wordSub fuel) fun remaining _ =>
        if choose then
          bind (emit .call ()) fun _ => binarySearchAux step remaining lo mid
        else
          bind (emit .wordAdd (mid+1)) fun next =>
          bind (emit .call ()) fun _ => binarySearchAux step remaining next hi
termination_by fuel _ _ => fuel
decreasing_by all_goals (try simp_all only [emit_val]); omega

theorem binarySearchAux_cost_le (step : ℕ → Comp Bool) (c : ℕ)
    (hc : ∀ i, (step i).cost ≤ c) :
    ∀ fuel lo hi, (binarySearchAux step fuel lo hi).cost ≤ fuel*(c+11)+2 := by
  intro fuel
  induction fuel with
  | zero => intro lo hi; simp [binarySearchAux,bind_cost',emit_cost]
  | succ fuel ih =>
    intro lo hi
    simp only [binarySearchAux,bind_cost',emit_bindProduced_cost,emit_val,emit_cost]
    by_cases hd : hi≤lo
    · simp only [decide_eq_true hd,↓reduceIte,pure_cost]
      nlinarith [Nat.zero_le (fuel*c)]
    · simp only [decide_eq_false hd,Bool.false_eq_true,↓reduceIte,bind_cost',emit_bindProduced_cost,emit_val,emit_cost]
      have h1 := hc ((lo+hi)/2)
      by_cases hok : (step ((lo+hi)/2)).val=true
      · simp only [hok,↓reduceIte,bind_cost',emit_bindProduced_cost,emit_val,emit_cost]
        have h2 := ih lo ((lo+hi)/2)
        nlinarith
      · simp only [hok,Bool.false_eq_true,↓reduceIte,bind_cost',emit_bindProduced_cost,emit_val,emit_cost]
        have h2 := ih ((lo+hi)/2+1) hi
        nlinarith

end Comp

/-! ### Las Vegas Randomized Computations (`LVComp`) -/

/-- A Las Vegas randomized computation is a discrete probability mass function
over deterministic traced computations `Comp α`.
Because `PMF` sums to `1`, every `LVComp α` terminates almost surely;
its support consists of all terminating outcomes; and its expected running
time is `∑' c, p c * (c.cost : ENNReal)`. -/
abbrev LVComp (α : Type) := PMF (Comp α)

namespace LVComp

open Classical

variable {α β : Type}

/-- Map a function over a PMF via `PMF.bind` and `PMF.pure`. -/
noncomputable def pmfMap (f : α → β) (p : PMF α) : PMF β :=
  p.bind (fun a => PMF.pure (f a))

theorem pmfMap_apply (f : α → β) (p : PMF α) (b : β) :
    pmfMap f p b = ∑' a : α, if b = f a then p a else 0 := by
  unfold pmfMap
  rw [PMF.bind_apply]
  congr 1; ext a
  rw [PMF.pure_apply]
  split_ifs <;> simp

theorem mem_support_pmfMap_iff (f : α → β) (p : PMF α) (b : β) :
    b ∈ (pmfMap f p).support ↔ ∃ a ∈ p.support, f a = b := by
  unfold pmfMap
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [PMF.mem_support_pure_iff] at hb
    exact ⟨a, ha, hb.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [PMF.mem_support_pure_iff]⟩

/-- Helper: reindex an `ENNReal` tsum along an injection whose range covers the support. -/
private theorem tsum_reindex_inj {ι κ : Type} (f : ι → κ) (hf : Function.Injective f)
    (g : κ → ENNReal) (hzero : ∀ k, k ∉ Set.range f → g k = 0) :
    (∑' i : ι, g (f i)) = ∑' k : κ, g k := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (fun i => f i.1) ?_ ?_ ?_
  · intro i1 i2 h; ext; exact hf h
  · intro k hk
    by_contra hnot
    have hr : k ∉ Set.range f := by
      rintro ⟨i, rfl⟩
      apply hnot
      exact ⟨⟨i, hk⟩, rfl⟩
    exact hk (hzero k hr)
  · intro i; rfl

/-- Expected operation count of a Las Vegas computation. -/
noncomputable def expectedCost (p : LVComp α) : ENNReal :=
  ∑' c : Comp α, p c * (c.cost : ENNReal)

/-- Every terminating outcome of `p` satisfies predicate `P`. -/
def AlwaysCorrect (p : LVComp α) (P : α → Prop) : Prop :=
  ∀ c ∈ p.support, P c.val

/-- Lift a deterministic computation to a Las Vegas computation. -/
noncomputable def ofComp (c : Comp α) : LVComp α := PMF.pure c

/-- Sequential composition of Las Vegas computations, concatenating traces. -/
noncomputable def seq (p : LVComp α) (f : α → LVComp β) : LVComp β :=
  p.bind (fun ca => pmfMap (fun cb : Comp β => (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β)) (f ca.val))

theorem ofComp_alwaysCorrect (c : Comp α) (P : α → Prop) (h : P c.val) :
    AlwaysCorrect (ofComp c) P := by
  intro c' hc'
  rw [ofComp, PMF.support_pure, Set.mem_singleton_iff] at hc'
  subst hc'; exact h

theorem ofComp_expectedCost (c : Comp α) : expectedCost (ofComp c) = (c.cost : ENNReal) := by
  unfold expectedCost ofComp
  rw [tsum_eq_single c]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem seq_alwaysCorrect (p : LVComp α) (f : α → LVComp β)
    (P : α → Prop) (Q : β → Prop)
    (hp : AlwaysCorrect p P)
    (hf : ∀ a, P a → AlwaysCorrect (f a) Q) :
    AlwaysCorrect (seq p f) Q := by
  intro c hc
  rw [seq, PMF.mem_support_bind_iff] at hc
  obtain ⟨ca, hca, hc'⟩ := hc
  rw [mem_support_pmfMap_iff] at hc'
  obtain ⟨cb, hcb, rfl⟩ := hc'
  exact hf ca.val (hp ca hca) cb hcb

theorem seq_expectedCost_le (p : LVComp α) (f : α → LVComp β)
    (P : α → Prop) (A B : ENNReal)
    (hp : AlwaysCorrect p P)
    (hA : expectedCost p ≤ A)
    (hB : ∀ a, P a → expectedCost (f a) ≤ B) :
    expectedCost (seq p f) ≤ A + B := by
  have hexact : expectedCost (seq p f) =
      expectedCost p + ∑' ca : Comp α, p ca * expectedCost (f ca.val) := by
    unfold expectedCost seq
    simp only [PMF.bind_apply, pmfMap_apply]
    calc
      ∑' c : Comp β, (∑' ca : Comp α, p ca * ∑' cb : Comp β,
          if c = ⟨cb.val, ca.trace ++ cb.trace⟩ then (f ca.val) cb else 0) * (c.cost : ENNReal)
          = ∑' c : Comp β, ∑' ca : Comp α,
              p ca * (∑' cb : Comp β,
                if c = ⟨cb.val, ca.trace ++ cb.trace⟩
                then (f ca.val) cb * (c.cost : ENNReal) else 0) := by
            congr 1; ext c
            rw [← ENNReal.tsum_mul_right]
            congr 1; funext ca
            rw [mul_assoc, ← ENNReal.tsum_mul_right]
            congr 1; congr 1; funext cb
            split_ifs <;> simp
      _ = ∑' ca : Comp α, p ca * ∑' c : Comp β, ∑' cb : Comp β,
            if c = ⟨cb.val, ca.trace ++ cb.trace⟩
            then (f ca.val) cb * (c.cost : ENNReal) else 0 := by
            rw [ENNReal.tsum_comm]
            congr 1; funext ca
            rw [ENNReal.tsum_mul_left]
      _ = ∑' ca : Comp α, p ca * ∑' cb : Comp β,
            (f ca.val) cb * ((ca.cost : ENNReal) + (cb.cost : ENNReal)) := by
            congr 1; funext ca; congr 1
            rw [ENNReal.tsum_comm]
            congr 1; funext cb
            rw [tsum_eq_single (⟨cb.val, ca.trace ++ cb.trace⟩ : Comp β)]
            · simp [Comp.cost]
            · intro c hc; simp [hc]
      _ = ∑' ca : Comp α, (p ca * (ca.cost : ENNReal) +
            p ca * ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal)) := by
            congr 1; ext ca
            have hsum : ∑' cb : Comp β, (f ca.val) cb * ((ca.cost : ENNReal) + (cb.cost : ENNReal))
                = (ca.cost : ENNReal) + ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal) := by
              simp_rw [mul_add]
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            rw [hsum, mul_add]
      _ = (∑' ca : Comp α, p ca * (ca.cost : ENNReal)) +
          (∑' ca : Comp α, p ca * ∑' cb : Comp β, (f ca.val) cb * (cb.cost : ENNReal)) :=
            ENNReal.tsum_add
  rw [hexact]
  have hsecond : (∑' ca : Comp α, p ca * expectedCost (f ca.val)) ≤ B := by
    calc
      (∑' ca : Comp α, p ca * expectedCost (f ca.val))
          ≤ ∑' ca : Comp α, p ca * B := by
            apply ENNReal.tsum_le_tsum
            intro ca
            by_cases hca : p ca = 0
            · simp [hca]
            · gcongr
              exact hB ca.val (hp ca ((PMF.mem_support_iff p ca).mpr hca))
      _ = (∑' ca : Comp α, p ca) * B := ENNReal.tsum_mul_right
      _ = B := by rw [PMF.tsum_coe, one_mul]
  exact add_le_add hA hsecond

/-- Probability that a trial `LVComp (Option α)` succeeds (returns `some _`). -/
noncomputable def successProb (trial : LVComp (Option α)) : ENNReal :=
  ∑' c : Comp (Option α), if c.val.isSome then trial c else 0

theorem successProb_le_one (trial : LVComp (Option α)) : successProb trial ≤ 1 := by
  unfold successProb
  calc
    (∑' c : Comp (Option α), if c.val.isSome then trial c else 0)
        ≤ ∑' c : Comp (Option α), trial c := by
          apply ENNReal.tsum_le_tsum; intro c; split_ifs <;> simp
    _ = 1 := PMF.tsum_coe trial

/-- Probability that a trial `LVComp (Option α)` fails (returns `none`). -/
noncomputable def failProb (trial : LVComp (Option α)) : ENNReal :=
  ∑' c : Comp (Option α), if c.val.isNone then trial c else 0

theorem successProb_add_failProb (trial : LVComp (Option α)) :
    successProb trial + failProb trial = 1 := by
  unfold successProb failProb
  rw [← ENNReal.tsum_add]
  have hpoint : ∀ c : Comp (Option α),
      (if c.val.isSome then trial c else 0) + (if c.val.isNone then trial c else 0) = trial c := by
    intro c; cases c.val <;> simp
  simp_rw [hpoint]
  exact PMF.tsum_coe trial

/-- Conditioning `trial` on returning `some x` (when `successProb trial > 0`). -/
noncomputable def condSuccess (trial : LVComp (Option α))
    (hpos : 0 < successProb trial) : PMF (Comp α) :=
  ⟨fun c => (trial ⟨some c.val, c.trace⟩) / successProb trial, by
    have hne0 : successProb trial ≠ 0 := ne_of_gt hpos
    have hnetop : successProb trial ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (successProb_le_one trial) ENNReal.one_lt_top)
    rw [ENNReal.summable.hasSum_iff]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    have heq : (∑' c : Comp α, trial ⟨some c.val, c.trace⟩) = successProb trial := by
      unfold successProb
      let f : Comp α → Comp (Option α) := fun c => ⟨some c.val, c.trace⟩
      have hf : Function.Injective f := by
        intro c1 c2 h
        cases c1; cases c2; simp [f] at h; simp [h]
      have h1 := tsum_reindex_inj f hf (fun x => if x.val.isSome then trial x else 0) (by
        intro x hx
        by_cases hs : x.val.isSome
        · exfalso; apply hx
          cases x with | mk xv xt =>
          cases xv with
          | none => simp at hs
          | some a => exact ⟨⟨a, xt⟩, rfl⟩
        · simp [hs])
      simpa [f] using h1
    rw [heq, ENNReal.div_self hne0 hnetop]⟩

/-- Conditioning `trial` on returning `none` (when `failProb trial > 0`). -/
noncomputable def condFail (trial : LVComp (Option α))
    (hpos : 0 < failProb trial) : PMF (Comp Unit) :=
  ⟨fun c => (trial ⟨none, c.trace⟩) / failProb trial, by
    have hne0 : failProb trial ≠ 0 := ne_of_gt hpos
    have hnetop : failProb trial ≠ ⊤ := by
      have hle : failProb trial ≤ 1 := by
        calc failProb trial ≤ successProb trial + failProb trial := le_add_self
          _ = 1 := successProb_add_failProb trial
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    rw [ENNReal.summable.hasSum_iff]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    have heq : (∑' c : Comp Unit, trial ⟨none, c.trace⟩) = failProb trial := by
      unfold failProb
      let f : Comp Unit → Comp (Option α) := fun c => ⟨none, c.trace⟩
      have hf : Function.Injective f := by
        intro c1 c2 h
        cases c1 with | mk u1 t1 =>
        cases c2 with | mk u2 t2 =>
        cases u1; cases u2; simp [f] at h; simp [h]
      have h1 := tsum_reindex_inj f hf (fun x => if x.val.isNone then trial x else 0) (by
        intro x hx
        by_cases hn : x.val.isNone
        · exfalso; apply hx
          cases x with | mk xv xt =>
          cases xv with
          | none => exact ⟨⟨(), xt⟩, rfl⟩
          | some _ => simp at hn
        · simp [hn])
      simpa [f] using h1
    rw [heq, ENNReal.div_self hne0 hnetop]⟩

/-- `k` independent failed trials. -/
noncomputable def repeatFailK (trial : LVComp (Option α)) (hf : 0 < failProb trial) :
    ℕ → LVComp Unit
  | 0 => ofComp (Comp.pure ())
  | k + 1 => seq (condFail trial hf) (fun _ => repeatFailK trial hf k)

/-- Geometric number of failures `k` with failure probability `q < 1` and success probability `p = 1 - q > 0`. -/
noncomputable def geomPMF (p q : ENNReal) (hp : 0 < p) (hpq : p + q = 1) : PMF ℕ :=
  ⟨fun k => q ^ k * p, by
    rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    have hqne : q ≠ ⊤ := by
      intro htop; rw [htop, add_top] at hpq; exact ENNReal.top_ne_one hpq
    have hsub : 1 - q = p := by rw [← hpq, ENNReal.add_sub_cancel_right hqne]
    rw [hsub]
    have hpne0 : p ≠ 0 := ne_of_gt hp
    have hpnetop : p ≠ ⊤ := by
      intro htop; rw [htop, top_add] at hpq; exact ENNReal.top_ne_one hpq
    exact ENNReal.inv_mul_cancel hpne0 hpnetop⟩

/-- Las Vegas `repeatUntil`: repeats independent draws of `trial` until `some a`
occurs. Terminates almost surely, preserves soundness of every terminating
outcome, and satisfies the exact Wald expected-cost bound `E[cost] ≤ E[trial] / p`. -/
noncomputable def repeatUntil (trial : LVComp (Option α))
    (hpos : 0 < successProb trial) : LVComp α :=
  if hf : 0 < failProb trial then
    (geomPMF (successProb trial) (failProb trial) hpos (successProb_add_failProb trial)).bind
      (fun k => seq (repeatFailK trial hf k) (fun _ => condSuccess trial hpos))
  else
    condSuccess trial hpos

theorem repeatUntil_alwaysCorrect (trial : LVComp (Option α))
    (hpos : 0 < successProb trial) (P : α → Prop)
    (hP : ∀ c ∈ trial.support, ∀ a, c.val = some a → P a) :
    AlwaysCorrect (repeatUntil trial hpos) P := by
  have hcond : AlwaysCorrect (condSuccess trial hpos) P := by
    intro c hc
    rw [PMF.mem_support_iff] at hc
    change trial ⟨some c.val, c.trace⟩ / successProb trial ≠ 0 at hc
    have hne : trial ⟨some c.val, c.trace⟩ ≠ 0 := by
      intro h0; simp [h0] at hc
    exact hP ⟨some c.val, c.trace⟩ ((PMF.mem_support_iff _ _).mpr hne) c.val rfl
  unfold repeatUntil
  split_ifs with hf
  · intro c hc
    rw [PMF.mem_support_bind_iff] at hc
    obtain ⟨k, _, hck⟩ := hc
    exact seq_alwaysCorrect (repeatFailK trial hf k) (fun _ => condSuccess trial hpos)
      (fun _ => True) P (fun _ _ => trivial) (fun _ _ => hcond) c hck
  · exact hcond

/-- Exact Wald / geometric expected-cost bound for `repeatUntil`:
`expectedCost (repeatUntil trial hpos) ≤ expectedCost trial / successProb trial`. -/
theorem repeatUntil_expectedCost_le (trial : LVComp (Option α))
    (hpos : 0 < successProb trial) :
    expectedCost (repeatUntil trial hpos) ≤ expectedCost trial / successProb trial := by
  set p := successProb trial
  set q := failProb trial
  have hpq : p + q = 1 := successProb_add_failProb trial
  have hpne0 : p ≠ 0 := ne_of_gt hpos
  have hpnetop : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (successProb_le_one trial) ENNReal.one_lt_top)
  set Cs := ∑' c : Comp (Option α), if c.val.isSome then trial c * (c.cost : ENNReal) else 0
  set Cf := ∑' c : Comp (Option α), if c.val.isNone then trial c * (c.cost : ENNReal) else 0
  have hsplit : Cs + Cf = expectedCost trial := by
    unfold expectedCost
    rw [← ENNReal.tsum_add]
    congr 1; ext c; cases c.val <;> simp
  have hCs : expectedCost (condSuccess trial hpos) = Cs / p := by
    unfold expectedCost condSuccess
    change (∑' c : Comp α, trial ⟨some c.val, c.trace⟩ / p * (c.cost : ENNReal)) = Cs / p
    have h1 : (∑' c : Comp α, trial ⟨some c.val, c.trace⟩ / p * (c.cost : ENNReal))
        = (∑' c : Comp α, trial ⟨some c.val, c.trace⟩ * (c.cost : ENNReal)) / p := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ p⁻¹]
      rw [ENNReal.tsum_mul_right]
    rw [h1]
    congr 1
    let f : Comp α → Comp (Option α) := fun c => ⟨some c.val, c.trace⟩
    have hf : Function.Injective f := by
      intro c1 c2 h; cases c1; cases c2; simp [f] at h; simp [h]
    have hr := tsum_reindex_inj f hf
      (fun x => if x.val.isSome then trial x * (x.cost : ENNReal) else 0) (by
        intro x hx
        by_cases hs : x.val.isSome
        · exfalso; apply hx
          cases x with | mk xv xt =>
          cases xv with
          | none => simp at hs
          | some a => exact ⟨⟨a, xt⟩, rfl⟩
        · simp [hs])
    simpa [f, Comp.cost, Cs] using hr
  unfold repeatUntil
  split_ifs with hfq
  · have hCf : expectedCost (condFail trial hfq) = Cf / q := by
      unfold expectedCost condFail
      change (∑' c : Comp Unit, trial ⟨none, c.trace⟩ / q * (c.cost : ENNReal)) = Cf / q
      have h1 : (∑' c : Comp Unit, trial ⟨none, c.trace⟩ / q * (c.cost : ENNReal))
          = (∑' c : Comp Unit, trial ⟨none, c.trace⟩ * (c.cost : ENNReal)) / q := by
        simp_rw [div_eq_mul_inv, mul_right_comm _ q⁻¹]
        rw [ENNReal.tsum_mul_right]
      rw [h1]
      congr 1
      let f : Comp Unit → Comp (Option α) := fun c => ⟨none, c.trace⟩
      have hf : Function.Injective f := by
        intro c1 c2 h
        cases c1 with | mk u1 t1 => cases c2 with | mk u2 t2 =>
        cases u1; cases u2; simp [f] at h; simp [h]
      have hr := tsum_reindex_inj f hf
        (fun x => if x.val.isNone then trial x * (x.cost : ENNReal) else 0) (by
          intro x hx
          by_cases hn : x.val.isNone
          · exfalso; apply hx
            cases x with | mk xv xt =>
            cases xv with
            | none => exact ⟨⟨(), xt⟩, rfl⟩
            | some _ => simp at hn
          · simp [hn])
      simpa [f, Comp.cost, Cf] using hr
    have hfailK : ∀ k, expectedCost (repeatFailK trial hfq k) ≤ (k : ENNReal) * (Cf / q) := by
      intro k
      induction k with
      | zero => simp [repeatFailK, ofComp_expectedCost]
      | succ k ih =>
        have hseq := seq_expectedCost_le (condFail trial hfq)
          (fun _ => repeatFailK trial hfq k) (fun _ => True) (Cf / q) ((k : ENNReal) * (Cf / q))
          (fun _ _ => trivial) hCf.le (fun _ _ => ih)
        calc expectedCost (repeatFailK trial hfq (k + 1))
            ≤ Cf / q + (k : ENNReal) * (Cf / q) := hseq
          _ = ((k + 1 : ℕ) : ENNReal) * (Cf / q) := by push_cast; ring
    have hbind : expectedCost ((geomPMF p q hpos hpq).bind
        (fun k => seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)))
        ≤ ∑' k : ℕ, (q ^ k * p) * ((k : ENNReal) * (Cf / q) + Cs / p) := by
      unfold expectedCost
      simp only [PMF.bind_apply]
      calc
        ∑' c : Comp α, (∑' k : ℕ, (geomPMF p q hpos hpq) k *
            (seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)) c) * (c.cost : ENNReal)
            = ∑' k : ℕ, (q ^ k * p) *
                expectedCost (seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)) := by
              have hstep1 : ∀ c : Comp α,
                  (∑' k : ℕ, (geomPMF p q hpos hpq) k *
                    (seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)) c) * (c.cost : ENNReal)
                  = ∑' k : ℕ, (q ^ k * p) *
                    ((seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)) c * (c.cost : ENNReal)) := by
                intro c
                rw [← ENNReal.tsum_mul_right]
                congr 1; ext k
                change (q ^ k * p) * _ * _ = _; ring
              simp_rw [hstep1]
              rw [ENNReal.tsum_comm]
              congr 1; ext k
              rw [ENNReal.tsum_mul_left]; rfl
        _ ≤ ∑' k : ℕ, (q ^ k * p) * ((k : ENNReal) * (Cf / q) + Cs / p) := by
              apply ENNReal.tsum_le_tsum; intro k
              gcongr
              exact seq_expectedCost_le _ _ (fun _ => True) _ _
                (fun _ _ => trivial) (hfailK k) (fun _ _ => hCs.le)
    have hqne0 : q ≠ 0 := ne_of_gt hfq
    have hqnetop : q ≠ ⊤ := by
      intro htop; rw [htop, add_top] at hpq; exact ENNReal.top_ne_one hpq
    have hgeom1 : (∑' k : ℕ, q ^ k * p) = 1 := PMF.tsum_coe (geomPMF p q hpos hpq)
    have hgeom_k : (∑' k : ℕ, (k : ENNReal) * (q ^ k * p)) = q / p := by
      have hdouble : (∑' k : ℕ, (k : ENNReal) * (q ^ k * p))
          = ∑' j : ℕ, ∑' k : ℕ, if j < k then q ^ k * p else 0 := by
        rw [ENNReal.tsum_comm]
        congr 1; ext k
        have hfin : (∑' j : ℕ, if j < k then q ^ k * p else 0) =
            ∑ j ∈ Finset.range k, (q ^ k * p) := by
          rw [tsum_eq_sum (s := Finset.range k)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj; simp [hj]
          · intro j hj; rw [Finset.mem_range] at hj; simp [hj]
        rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hdouble]
      have htail : ∀ j : ℕ, (∑' k : ℕ, if j < k then q ^ k * p else 0) = q ^ (j + 1) := by
        intro j
        have hshift : (∑' k : ℕ, if j < k then q ^ k * p else 0)
            = ∑' m : ℕ, q ^ (m + (j + 1)) * p := by
          let f : ℕ → ℕ := fun m => m + (j + 1)
          have hf : Function.Injective f := fun m1 m2 h => by dsimp [f] at h; omega
          have hr := tsum_reindex_inj f hf (fun k => if j < k then q ^ k * p else 0) (by
            intro k hk
            by_cases hlt : j < k
            · exfalso; apply hk
              exact ⟨k - (j + 1), by dsimp [f]; omega⟩
            · simp [hlt])
          rw [← hr]
          congr 1; ext m
          have : j < m + (j + 1) := by omega
          simp [f, this]
        rw [hshift]
        have hpow : ∀ m : ℕ, q ^ (m + (j + 1)) * p = q ^ (j + 1) * (q ^ m * p) := by
          intro m; rw [pow_add]; ring
        simp_rw [hpow]
        rw [ENNReal.tsum_mul_left, hgeom1, mul_one]
      simp_rw [htail]
      have hpow1 : ∀ j : ℕ, q ^ (j + 1) = q * q ^ j := fun j => by rw [pow_succ]; ring
      simp_rw [hpow1]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : 1 - q = p := by rw [← hpq, ENNReal.add_sub_cancel_right hqnetop]
      rw [hsub, div_eq_mul_inv]
    calc
      expectedCost ((geomPMF p q hpos hpq).bind
          (fun k => seq (repeatFailK trial hfq k) (fun _ => condSuccess trial hpos)))
          ≤ ∑' k : ℕ, ((k : ENNReal) * (q ^ k * p) * (Cf / q) + (q ^ k * p) * (Cs / p)) := by
            refine hbind.trans (le_of_eq ?_)
            congr 1; ext k; ring
      _ = (∑' k : ℕ, (k : ENNReal) * (q ^ k * p)) * (Cf / q) +
          (∑' k : ℕ, q ^ k * p) * (Cs / p) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ = (q / p) * (Cf / q) + 1 * (Cs / p) := by rw [hgeom_k, hgeom1]
      _ = Cf / p + Cs / p := by
            rw [one_mul]
            congr 1
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm q p⁻¹, mul_assoc,
                mul_comm Cf q⁻¹, ← mul_assoc q q⁻¹, ENNReal.mul_inv_cancel hqne0 hqnetop,
                one_mul, mul_comm, ← div_eq_mul_inv]
      _ = (Cs + Cf) / p := by rw [add_comm, ENNReal.add_div]
      _ = expectedCost trial / p := by rw [hsplit]
  · have hq0 : q = 0 := le_antisymm (not_lt.mp hfq) zero_le
    have hp1 : p = 1 := by rw [hq0, add_zero] at hpq; exact hpq
    rw [hCs, hp1, div_one, div_one]
    rw [← hsplit]
    exact le_self_add

/-- Uniform PMF on `Fin B` for `0 < B`. -/
noncomputable def uniformFinPMF (B : ℕ) (hB : 0 < B) : PMF (Fin B) :=
  ⟨fun _ => (B : ENNReal)⁻¹, by
    rw [ENNReal.summable.hasSum_iff, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hB)) (ENNReal.natCast_ne_top B)⟩

@[simp] theorem uniformFinPMF_apply (B : ℕ) (hB : 0 < B) (r : Fin B) :
    uniformFinPMF B hB r = (B : ENNReal)⁻¹ := rfl

/-- Single rejection-sampling trial for `uniformFin`. -/
private noncomputable def uniformTrial (h : ℕ) (hh : 0 < h) : LVComp (Option (Fin h)) :=
  let B := 2 ^ (Nat.clog 2 h)
  pmfMap (fun r : Fin B =>
    if hr : r.val < h then (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp]⟩ : Comp (Option (Fin h)))
    else ⟨none, [.randWord, .wordCmp]⟩)
    (uniformFinPMF B (pow_pos (by norm_num) _))

private theorem uniformTrial_successProb (h : ℕ) (hh : 0 < h) :
    (1 : ENNReal) / 2 ≤ successProb (uniformTrial h hh) := by
  set B := 2 ^ (Nat.clog 2 h)
  have hB_pos : 0 < B := pow_pos (by norm_num) _
  have hh_le_B : h ≤ B := Nat.le_pow_clog (by norm_num) h
  have hB_lt : B < 2 * h := by
    by_cases h1 : h = 1
    · subst h1; simp [B, Nat.clog]
    · have hpos : 0 < Nat.clog 2 h := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 h - 1) < h :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
      have : B = 2 * 2 ^ (Nat.clog 2 h - 1) := by
        dsimp only [B]
        conv_lhs => rw [show Nat.clog 2 h = (Nat.clog 2 h - 1) + 1 by omega, pow_succ]
        ring
      omega
  have hexact : successProb (uniformTrial h hh) = (h : ENNReal) / (B : ENNReal) := by
    unfold successProb uniformTrial
    have hmap : ∀ c : Comp (Option (Fin h)),
        (if c.val.isSome then
          pmfMap (fun r : Fin B =>
            if hr : r.val < h then (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp]⟩ : Comp (Option (Fin h)))
            else ⟨none, [.randWord, .wordCmp]⟩) (uniformFinPMF B hB_pos) c else 0)
        = ∑' r : Fin B, if hr : r.val < h then
            if c = ⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp]⟩ then (B : ENNReal)⁻¹ else 0
          else 0 := by
      intro c; rw [pmfMap_apply]
      by_cases hs : c.val.isSome
      · simp only [hs, ↓reduceIte]; congr 1; ext r
        by_cases hr : r.val < h
        · simp only [hr, ↓reduceDIte, uniformFinPMF_apply]
        · simp only [hr, ↓reduceDIte]
          split_ifs with heq
          · exfalso; subst heq; simp at hs
          · rfl
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        symm; simp only [ENNReal.tsum_eq_zero]; intro r
        by_cases hr : r.val < h
        · simp only [hr, ↓reduceDIte]
          split_ifs with heq
          · exfalso; subst heq; simp at hs
          · rfl
        · simp only [hr, ↓reduceDIte]
    rw [tsum_congr hmap, ENNReal.tsum_comm]
    have hinner : ∀ r : Fin B,
        (∑' c : Comp (Option (Fin h)),
          if hr : r.val < h then
            if c = ⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp]⟩ then (B : ENNReal)⁻¹ else 0
          else 0) = if r.val < h then (B : ENNReal)⁻¹ else 0 := by
      intro r; split_ifs with hr
      · rw [tsum_eq_single (⟨some ⟨r.val, hr⟩, [.randWord, .wordCmp]⟩ : Comp (Option (Fin h)))]
        · simp
        · intro c hc; simp [hc]
      · simp
    simp_rw [hinner]
    rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun r : Fin B => r.val < h)).card = h := by
      have : Finset.univ.filter (fun r : Fin B => r.val < h) =
          Finset.image (fun x : Fin h => (⟨x.val, lt_of_lt_of_le x.isLt hh_le_B⟩ : Fin B)) Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr; exact ⟨⟨r.val, hr⟩, by ext; rfl⟩
        · rintro ⟨x, rfl⟩; exact x.isLt
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro x y hxy; ext; exact congrArg (fun z : Fin B => z.val) hxy
    rw [hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [hexact]
  have hBne0 : (B : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB_pos)
  have hBnetop : (B : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top B
  rw [ENNReal.le_div_iff_mul_le (Or.inl hBne0) (Or.inl hBnetop)]
  rw [div_eq_mul_inv, one_mul, mul_comm]
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  exact_mod_cast (show B ≤ h * 2 by omega)

/-- Legacy value-law reference for rejection sampling. Its two-event trial
annotations omit the explicit loop controls and range preparation, so this is
not the public executable sampler. `PreparedUniformRange` executes the counted
word-based implementation; the bound below pertains only to this reference. -/
noncomputable def uniformFin (h : ℕ) (hh : 0 < h) : LVComp (Fin h) :=
  repeatUntil (uniformTrial h hh) (lt_of_lt_of_le (by norm_num) (uniformTrial_successProb h hh))

theorem uniformFin_expectedCost_le (h : ℕ) (hh : 0 < h) :
    expectedCost (uniformFin h hh) ≤ 4 := by
  unfold uniformFin
  have htrial_cost : expectedCost (uniformTrial h hh) ≤ 2 := by
    unfold expectedCost
    have h2 : ∀ c : Comp (Option (Fin h)),
        (uniformTrial h hh) c * (c.cost : ENNReal) ≤ (uniformTrial h hh) c * 2 := by
      intro c
      by_cases hc : c ∈ (uniformTrial h hh).support
      · unfold uniformTrial at hc
        rw [mem_support_pmfMap_iff] at hc
        obtain ⟨r, _, rfl⟩ := hc
        split_ifs <;> simp [Comp.cost]
      · rw [PMF.mem_support_iff, not_not] at hc; simp [hc]
    calc
      ∑' c, (uniformTrial h hh) c * (c.cost : ENNReal)
          ≤ ∑' c, (uniformTrial h hh) c * 2 := ENNReal.tsum_le_tsum h2
      _ = (∑' c, (uniformTrial h hh) c) * 2 := ENNReal.tsum_mul_right
      _ = 2 := by rw [PMF.tsum_coe, one_mul]
  have hsucc := uniformTrial_successProb h hh
  calc
    expectedCost (repeatUntil (uniformTrial h hh) _)
        ≤ expectedCost (uniformTrial h hh) / successProb (uniformTrial h hh) :=
          repeatUntil_expectedCost_le (uniformTrial h hh) _
    _ ≤ 2 / ((1 : ENNReal) / 2) := ENNReal.div_le_div htrial_cost hsucc
    _ = 4 := by
      rw [div_eq_mul_inv, one_div, inv_inv]; norm_num

end LVComp

end SSSP.Model
