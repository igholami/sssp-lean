import SSSP.Primitives.WordPower
import SSSP.Model.Asymptotics

/-! Compute and retain the integer branch threshold before dispatching. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives

structure StoredShortestPathCase (n : ℕ) where
  logSize : ℕ
  logSize_eq : logSize = L n
  threshold : ℕ
  threshold_eq : threshold = (L n) ^ 64
  singleton : Bool
  singleton_eq : singleton = decide (n = 1)
  bounded : Bool
  bounded_eq : bounded = decide (n ≤ (L n) ^ 64)

noncomputable def buildStoredShortestPathCase (n : ℕ) : Comp (StoredShortestPathCase n) := by
  let input := Comp.emit .wordAdd (n + 2)
  let width := wordClog input.val
  let power := wordPower width.val 64
  let single := Comp.emit .wordCmp (decide (n = 1))
  let small := Comp.emit .wordCmp (decide (n ≤ power.val))
  have hw : width.val = L n := wordClog_correct (n + 2)
  have hp : power.val = (L n) ^ 64 := by
    rw [wordPower_val, hw]
  let output : StoredShortestPathCase n := {
    logSize := width.val
    logSize_eq := hw
    threshold := power.val
    threshold_eq := hp
    singleton := single.val
    singleton_eq := rfl
    bounded := small.val
    bounded_eq := by change decide (n ≤ power.val) = _; rw [hp] }
  exact ⟨output, input.trace ++ width.trace ++ power.trace ++ single.trace ++
    small.trace ++ List.replicate 4 Op.arrayWrite⟩

private theorem clog_le_input (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : x ≤ 2 ^ x)

theorem buildStoredShortestPathCase_cost (n : ℕ) :
    (buildStoredShortestPathCase n).cost ≤ 4000 * (n + 1) := by
  have hw : (wordClog (n + 2)).val = L n := wordClog_correct (n + 2)
  have hwidth : (wordClog (n + 2)).cost ≤ 8 * L n + 4 := wordClog_cost (n + 2)
  have hp := wordPower_cost (L n) 64
  have hL : L n ≤ n + 2 := clog_le_input (n + 2)
  have hlog : Nat.clog 2 (L n + 1) ≤ n + 2 := by
    apply Nat.clog_le_of_le_pow
    have h : n+2<2^(n+2) := Nat.lt_two_pow_self
    omega
  unfold buildStoredShortestPathCase
  dsimp only [Comp.emit, Comp.cost]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  change 1 + (wordClog (n + 2)).cost +
    (wordPower (wordClog (n + 2)).val 64).cost + 1 + 1 + 4 ≤ _
  rw [hw]
  omega

theorem buildStoredShortestPathCase_cost_linear (n : ℕ) (hn : 1 ≤ n) :
    (buildStoredShortestPathCase n).cost ≤ 8000 * n := by
  have h := buildStoredShortestPathCase_cost n
  omega

noncomputable def dispatchStoredShortestPathCases {α : Type} (n : ℕ)
    (singleton bounded large : Unit → LVComp α) : LVComp α :=
  LVComp.seq (LVComp.ofComp (buildStoredShortestPathCase n)) fun choice =>
    if choice.singleton then singleton () else if choice.bounded then bounded () else large ()

theorem dispatchStoredShortestPathCases_eq {α : Type} (n : ℕ)
    (singleton bounded large : Unit → LVComp α) :
    dispatchStoredShortestPathCases n singleton bounded large =
      LVComp.seq (LVComp.ofComp (buildStoredShortestPathCase n))
        (fun _ => if n = 1 then singleton () else if n ≤ (L n) ^ 64 then bounded () else large ()) := by
  unfold dispatchStoredShortestPathCases
  congr 1
  funext choice
  simp only [choice.singleton_eq, choice.bounded_eq, decide_eq_true_eq]

end SSSP.Outer
