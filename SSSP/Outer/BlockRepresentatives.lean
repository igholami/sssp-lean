import SSSP.Model.CostModel
import Mathlib.Tactic

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model

noncomputable def scanBlockRepresentatives {n k : ℕ} (block : Fin n → Fin k) :
    List (Fin n) → Comp (Fin k → Option (Fin n))
  | [] => Comp.emitN .arrayWrite k (fun _ => none)
  | i :: rest =>
      Comp.bind (scanBlockRepresentatives block rest) fun reps =>
      Comp.bind (Comp.emit .arrayRead (block i)) fun B =>
        Comp.emit .arrayWrite (Function.update reps B (some i))

theorem scanBlockRepresentatives_cost {n k : ℕ} (block : Fin n → Fin k) (is : List (Fin n)) :
    (scanBlockRepresentatives block is).cost = k + 2 * is.length := by
  induction is with
  | nil => simp [scanBlockRepresentatives]
  | cons i rest ih =>
    simp only [scanBlockRepresentatives, Comp.bind_cost', Comp.emitN_cost, Comp.emit_cost, Comp.emit_val, ih,
      List.length_cons]
    omega

theorem scanBlockRepresentatives_correct {n k : ℕ} (block : Fin n → Fin k) (is : List (Fin n)) :
    ∀ B i, (scanBlockRepresentatives block is).val B = some i → block i = B ∧ i ∈ is := by
  induction is with
  | nil => intro B i h; cases h
  | cons j rest ih =>
    simp only [scanBlockRepresentatives, Comp.bind_val', Comp.emit_val]
    intro B i h
    by_cases hB : B = block j
    · subst B
      rw [Function.update_self] at h
      have hij := Option.some.inj h
      subst i
      exact ⟨rfl, List.mem_cons_self ..⟩
    · rw [Function.update_of_ne hB] at h
      obtain ⟨hb,hm⟩ := ih B i h
      exact ⟨hb,List.mem_cons_of_mem _ hm⟩

theorem scanBlockRepresentatives_complete {n k : ℕ} (block : Fin n → Fin k)
    (is : List (Fin n)) (B : Fin k) (hex : ∃ i ∈ is, block i = B) :
    ∃ i, (scanBlockRepresentatives block is).val B = some i := by
  induction is with
  | nil => obtain ⟨i,hi,_⟩ := hex; cases hi
  | cons j rest ih =>
    simp only [scanBlockRepresentatives, Comp.bind_val', Comp.emit_val]
    by_cases hB : B = block j
    · subst B; exact ⟨j,Function.update_self ..⟩
    · rw [Function.update_of_ne hB]
      apply ih
      obtain ⟨i,hi,hb⟩ := hex
      rcases List.mem_cons.mp hi with rfl | hi
      · exact False.elim (hB hb.symm)
      · exact ⟨i,hi,hb⟩

/-- The representative is read from the array produced by the linear scan,
with totality certified by surjectivity of the supplied block identifiers. -/
noncomputable def buildBlockRepresentatives {n k : ℕ} (block : Fin n → Fin k)
    (hs : Function.Surjective block) : Comp { reps : Fin k → Fin n // ∀ B, block (reps B) = B } := by
  let scan := scanBlockRepresentatives block (List.finRange n)
  have hsome : ∀ B, (scan.val B).isSome := by
    intro B
    obtain ⟨i,hi⟩ := hs B
    obtain ⟨j,hj⟩ := scanBlockRepresentatives_complete block (List.finRange n) B
      ⟨i,List.mem_finRange i,hi⟩
    rw [hj]
    trivial
  let reps := fun B => (scan.val B).get (hsome B)
  have hc : ∀ B, block (reps B) = B := by
    intro B
    exact (scanBlockRepresentatives_correct block (List.finRange n) B (reps B)
      (Option.some_get (hsome B)).symm).1
  exact ⟨⟨reps,hc⟩,scan.trace⟩

 theorem buildBlockRepresentatives_cost {n k : ℕ} (block : Fin n → Fin k)
    (hs : Function.Surjective block) : (buildBlockRepresentatives block hs).cost = k + 2 * n := by
  change (scanBlockRepresentatives block (List.finRange n)).cost = _
  rw [scanBlockRepresentatives_cost, List.length_finRange]

end SSSP.Outer
