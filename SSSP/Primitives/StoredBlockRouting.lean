import SSSP.Model.CertifiedBind
import SSSP.Primitives.BlockRoutingArithmetic

/-! Linear block routing by counters. Division and multiplication occur only
in the returned specifications, never in the routing program. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

abbrev BlockRoutingEntry := ℕ × ℕ × ℕ

noncomputable def blockRoutingLoop (B : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Array BlockRoutingEntry → Comp (Array BlockRoutingEntry × ℕ)
  | 0, block, offset, _, out =>
    Comp.bind (Comp.emit .wordCmp false) fun stop =>
    Comp.bind (Comp.emit .branch stop) fun _ =>
    Comp.bind (Comp.emit .wordCmp (decide (offset = 0))) fun zeroOffset =>
    Comp.bind (Comp.emit .branch zeroOffset) fun zeroOffset =>
      if zeroOffset then Comp.pure (out, block)
      else Comp.bind (Comp.emit .wordAdd (block + 1)) fun count => Comp.pure (out, count)
  | fuel + 1, block, offset, start, out =>
    Comp.bind (Comp.emit .wordCmp true) fun live =>
    Comp.bind (Comp.emit .branch live) fun _ =>
    Comp.bind (Comp.emitN .arrayWrite 3 (out.push (block, offset, start))) fun next =>
    Comp.bind (Comp.emit .wordAdd (offset + 1)) fun offset' =>
    Comp.bind (Comp.emit .wordCmp (decide (offset' = B))) fun full =>
    Comp.bind (Comp.emit .branch full) fun full =>
      if full then
        Comp.bind (Comp.emit .wordAdd (block + 1)) fun block' =>
        Comp.bind (Comp.emit .wordAdd (start + B)) fun start' =>
        (Comp.emit .wordSub fuel).bindCertified fun fuel' _ =>
          blockRoutingLoop B fuel' block' 0 start' next
      else
        (Comp.emit .wordSub fuel).bindCertified fun fuel' _ =>
          blockRoutingLoop B fuel' block offset' start next
termination_by fuel _ _ _ _ => fuel
decreasing_by
  all_goals
    simp_all only [Comp.emit_val]
    omega

private theorem blockRouting_push_spec (B block offset start : ℕ)
    (out : Array BlockRoutingEntry) (hB : 1 ≤ B)
    (hpos : out.size = block * B + offset) (hr : offset < B) (hs : start = block * B)
    (hout : ∀ i (hi : i < out.size), out[i]'hi = (i / B, i % B, (i / B) * B)) :
    ∀ i (hi : i < (out.push (block, offset, start)).size),
      (out.push (block, offset, start))[i]'hi = (i / B, i % B, (i / B) * B) := by
  intro i hi
  by_cases hold : i < out.size
  · simpa only [Array.getElem_push, hold, ↓reduceDIte] using hout i hold
  · have heq : i = out.size := by
      simp only [Array.size_push] at hi
      omega
    subst i
    simpa only [Array.getElem_push, Nat.lt_irrefl, ↓reduceDIte] using
      blockRoutingEntry_eq B block offset start out.size hB hpos hr hs

theorem blockRoutingLoop_spec (B : ℕ) (hB : 1 ≤ B) (fuel block offset start : ℕ)
    (out : Array BlockRoutingEntry)
    (hpos : out.size = block * B + offset) (hr : offset < B) (hs : start = block * B)
    (hout : ∀ i (hi : i < out.size), out[i]'hi = (i / B, i % B, (i / B) * B)) :
    let result := (blockRoutingLoop B fuel block offset start out).val
    result.1.size = out.size + fuel ∧
      (∀ i (hi : i < result.1.size), result.1[i]'hi = (i / B, i % B, (i / B) * B)) ∧
      result.2 = (out.size + fuel + B - 1) / B := by
  induction fuel generalizing block offset start out with
  | zero =>
    have hc := blockRoutingCeil_eq B block offset out.size hB hpos hr
    rw [blockRoutingLoop]
    dsimp only [Comp.bind, Comp.emit, Comp.pure]
    by_cases hz : offset = 0
    · simp only [hz, decide_true, ↓reduceIte]
      exact ⟨by omega, hout, by simpa only [hz, ↓reduceIte, Nat.add_zero] using hc⟩
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hout, by simpa only [hz, ↓reduceIte, Nat.add_zero] using hc⟩
  | succ fuel ih =>
    have hpush := blockRouting_push_spec B block offset start out hB hpos hr hs hout
    rw [blockRoutingLoop]
    dsimp only [Comp.bind, Comp.emit, Comp.emitN, Comp.pure, Comp.bindCertified]
    by_cases hfull : offset + 1 = B
    · simp only [hfull, decide_true, ↓reduceIte]
      have hpos' : (out.push (block, offset, start)).size = (block + 1) * B + 0 := by
        simp only [Array.size_push, Nat.add_mul, Nat.one_mul]
        omega
      have hs' : start + B = (block + 1) * B := by
        rw [hs, Nat.add_mul, Nat.one_mul]
      have h := ih (block + 1) 0 (start + B) (out.push (block, offset, start))
        hpos' (by omega) hs' hpush
      have hsize : (out.push (block, offset, start)).size + fuel = out.size + (fuel + 1) := by
        simp only [Array.size_push]
        omega
      simpa only [hsize] using h
    · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos' : (out.push (block, offset, start)).size = block * B + (offset + 1) := by
        simp only [Array.size_push]
        omega
      have h := ih block (offset + 1) start (out.push (block, offset, start))
        hpos' (by omega) hs hpush
      have hsize : (out.push (block, offset, start)).size + fuel = out.size + (fuel + 1) := by
        simp only [Array.size_push]
        omega
      simpa only [hsize] using h

theorem blockRoutingLoop_cost (B fuel block offset start : ℕ) (out : Array BlockRoutingEntry) :
    (blockRoutingLoop B fuel block offset start out).cost ≤ 11 * fuel + 5 := by
  induction fuel generalizing block offset start out with
  | zero =>
    rw [blockRoutingLoop]
    dsimp only [Comp.bind, Comp.emit, Comp.pure, Comp.cost]
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  | succ fuel ih =>
    rw [blockRoutingLoop]
    dsimp only [Comp.bind, Comp.emit, Comp.emitN, Comp.pure, Comp.bindCertified, Comp.cost]
    split_ifs with h
    · have hc := ih (block + 1) 0 (start + B) (out.push (block, offset, start))
      dsimp only [Comp.cost] at hc
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    · have hc := ih block (offset + 1) start (out.push (block, offset, start))
      dsimp only [Comp.cost] at hc
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega

structure StoredBlockRouting (n B : ℕ) where
  positions : Array BlockRoutingEntry
  size_eq : positions.size = n
  entry_eq : ∀ i (hi : i < positions.size), positions[i]'hi = (i / B, i % B, (i / B) * B)
  blocks : ℕ
  blocks_eq : blocks = (n + B - 1) / B

noncomputable def buildStoredBlockRouting (n B : ℕ) (hB : 1 ≤ B) :
    Comp (StoredBlockRouting n B) := by
  let initial := Comp.emitN .arrayWrite (n + 1) (Array.mkEmpty n : Array BlockRoutingEntry)
  let result := blockRoutingLoop B n 0 0 0 initial.val
  have hi : initial.val.size = 0 := by simp [initial, Comp.emitN_val]
  have spec := blockRoutingLoop_spec B hB n 0 0 0 initial.val
    (by simp [hi]) (by omega) (by simp) (by intro i h; rw [hi] at h; omega)
  have hn : result.val.1.size = n := by simpa only [result, hi, Nat.zero_add] using spec.1
  exact ⟨{
    positions := result.val.1
    size_eq := hn
    entry_eq := spec.2.1
    blocks := result.val.2
    blocks_eq := by simpa only [result, hi, Nat.zero_add] using spec.2.2 },
      initial.trace ++ result.trace⟩

theorem buildStoredBlockRouting_cost (n B : ℕ) (hB : 1 ≤ B) :
    (buildStoredBlockRouting n B hB).cost ≤ 12 * n + 6 := by
  unfold buildStoredBlockRouting
  dsimp only [Comp.cost]
  simp only [List.length_append, Comp.emitN, List.length_replicate]
  have h := blockRoutingLoop_cost B n 0 0 0 (Array.mkEmpty n)
  dsimp only [Comp.cost] at h
  omega

end SSSP.Primitives
