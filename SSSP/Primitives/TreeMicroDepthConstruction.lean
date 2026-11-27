import SSSP.Primitives.TreeQueriesCore

/-! Materialize the relative-depth prefix for one universal micro-table mask.
Signed depths are represented by two nonnegative counters, so the executable
pass needs only bit tests, additions, indexed reads, and writes. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

abbrev StoredSignedDepth := ℕ × ℕ

def storedSignedValue (d : StoredSignedDepth) : ℤ := (d.1 : ℤ) - (d.2 : ℤ)

def microDepthStep (mask position : ℕ) (table : ℕ → StoredSignedDepth) :
    Comp (ℕ → StoredSignedDepth) :=
  Comp.bind (Comp.emit .arrayRead (table position)) fun previous =>
  Comp.bind (Comp.emit .wordBit (mask.testBit position)) fun up =>
  Comp.bind (Comp.emit .wordAdd
    (if up then (previous.1 + 1, previous.2) else (previous.1, previous.2 + 1))) fun next =>
  Comp.bind (Comp.emit .wordAdd (position + 1)) fun successor =>
    Comp.emit .arrayWrite (Function.update table successor next)

@[simp] theorem microDepthStep_cost (mask position : ℕ) (table : ℕ → StoredSignedDepth) :
    (microDepthStep mask position table).cost = 5 := rfl

def microDepthPrefix (mask : ℕ) : ℕ → Comp (ℕ → StoredSignedDepth)
  | 0 => Comp.emit .arrayWrite (fun _ => (0,0))
  | count + 1 => Comp.bind (microDepthPrefix mask count) (microDepthStep mask count)

theorem microDepthPrefix_correct (mask count position : ℕ) (hp : position ≤ count) :
    storedSignedValue ((microDepthPrefix mask count).val position) =
      relDepthFromMask mask position := by
  induction count generalizing position with
  | zero => have he : position = 0 := by omega
            subst position
            rfl
  | succ count ih =>
    simp only [microDepthPrefix,Comp.bind_val',microDepthStep,Comp.emit_val]
    by_cases he : position = count + 1
    · subst position
      rw [Function.update_self]
      have hi := ih count (le_refl _)
      by_cases hb : mask.testBit count
      · simp only [hb,↓reduceIte,relDepthFromMask,storedSignedValue] at *
        push_cast
        omega
      · simp only [hb,↓reduceIte,relDepthFromMask,storedSignedValue] at *
        push_cast
        omega
    · rw [Function.update_of_ne he]
      exact ih position (by omega)

@[simp] theorem microDepthPrefix_cost (mask count : ℕ) :
    (microDepthPrefix mask count).cost = 1 + 5 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [microDepthPrefix,Comp.bind_cost',microDepthStep_cost,ih]
    omega

/-- Compare two signed depth counters using two cross-additions. -/
def storedSignedDepthLess (left right : StoredSignedDepth) : Comp Bool :=
  Comp.bind (Comp.emit .wordAdd (left.1 + right.2)) fun lhs =>
  Comp.bind (Comp.emit .wordAdd (right.1 + left.2)) fun rhs =>
    Comp.emit .wordCmp (decide (lhs < rhs))

@[simp] theorem storedSignedDepthLess_correct (left right : StoredSignedDepth) :
    (storedSignedDepthLess left right).val =
      decide (storedSignedValue left < storedSignedValue right) := by
  simp only [storedSignedDepthLess,Comp.bind_val',Comp.emit_val]
  have h : (left.1 + right.2 < right.1 + left.2) ↔
      storedSignedValue left < storedSignedValue right := by
    simp only [storedSignedValue]
    omega
  by_cases hn : left.1 + right.2 < right.1 + left.2
  · simp [hn,h.mp hn]
  · have hi : ¬ storedSignedValue left < storedSignedValue right := fun hi => hn (h.mpr hi)
    simp [hn,hi]

@[simp] theorem storedSignedDepthLess_cost (left right : StoredSignedDepth) :
    (storedSignedDepthLess left right).cost = 3 := rfl

/-- Scan one micro interval using the materialized signed-depth array. -/
def storedMicroArgMinAux (table : ℕ → StoredSignedDepth) (left : ℕ) :
    ℕ → ℕ → Comp ℕ
  | 0,best => Comp.emit .wordAdd best
  | steps+1,best =>
    Comp.bind (storedMicroArgMinAux table left steps best) fun previous =>
    Comp.bind (Comp.emit .wordAdd (left+steps+1)) fun current =>
    Comp.bind (Comp.emit .arrayRead (table current)) fun currentDepth =>
    Comp.bind (Comp.emit .arrayRead (table previous)) fun previousDepth =>
    Comp.bind (storedSignedDepthLess currentDepth previousDepth) fun lower =>
      Comp.emit .wordAdd (if lower then current else previous)

theorem storedMicroArgMinAux_correct (mask limit : ℕ) (table : ℕ → StoredSignedDepth)
    (ht : ∀ i, i ≤ limit → storedSignedValue (table i) = relDepthFromMask mask i)
    (left steps best : ℕ) (hl : left+steps ≤ limit) (hb : best ≤ limit) :
    (storedMicroArgMinAux table left steps best).val = microArgMinAux mask left steps best ∧
    (storedMicroArgMinAux table left steps best).val ≤ limit := by
  induction steps with
  | zero => exact ⟨rfl,hb⟩
  | succ steps ih =>
    have hp := ih (by omega)
    simp only [storedMicroArgMinAux,Comp.bind_val',Comp.emit_val,
      storedSignedDepthLess_correct]
    rw [ht (left+steps+1) (by omega),ht _ hp.2,hp.1]
    by_cases hlt : relDepthFromMask mask (left+steps+1) <
        relDepthFromMask mask (microArgMinAux mask left steps best)
    · simp [microArgMinAux,hlt]
      omega
    · simpa [microArgMinAux,hlt,hp.1] using hp.2

@[simp] theorem storedMicroArgMinAux_cost (table : ℕ → StoredSignedDepth)
    (left steps best : ℕ) :
    (storedMicroArgMinAux table left steps best).cost = 1+7*steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [storedMicroArgMinAux,Comp.bind_cost',Comp.emit_cost,
      storedSignedDepthLess_cost,ih]
    omega

end SSSP.Primitives
