import SSSP.Primitives.SFMDescriptorSize

/-! A proof-only count of visited stored nodes. Both unsuccessful interval
checks and the full-covered nodes are counted. It bounds the actual traversal
work even when a capacity failure stops execution early. -/
set_option autoImplicit false
namespace SSSP.Primitives

noncomputable def descriptorVisitsReference {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper : ℕ) : ℕ → Fin nodes → ℕ
  | 0,_ => 1
  | height+1,node =>
      if (routing.upper.view node).val≤lower then 1
      else if upper≤(routing.lower.view node).val then 1
      else if lower≤(routing.lower.view node).val ∧ (routing.upper.view node).val≤upper then 1
      else 1+descriptorVisitsReference routing lower upper height (routing.left.view node)+
        descriptorVisitsReference routing lower upper height (routing.right.view node)

private theorem visits_outside {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes)
    (outside : (routing.upper.view node).val≤lower ∨ upper≤(routing.lower.view node).val) :
    descriptorVisitsReference routing lower upper height node=1 := by
  cases height <;> rcases outside with before|after <;> simp_all [descriptorVisitsReference]

private theorem visits_full {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height) (inside : lower≤base ∧ base+2^height≤upper) :
    descriptorVisitsReference routing lower upper height node=1 := by
  have hb := tree.bounds
  have hp := Nat.two_pow_pos height
  cases height <;> simp only [descriptorVisitsReference] <;> split_ifs <;> first | rfl | omega

/-- At most two boundary paths are open at every level. The one-sided bounds
are retained explicitly so the recurrence stays linear in height. -/
theorem descriptorVisits_bound {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height) :
    descriptorVisitsReference routing lower upper height node≤8*height+1 ∧
    (lower≤base → descriptorVisitsReference routing lower upper height node≤4*height+1) ∧
    (base+2^height≤upper → descriptorVisitsReference routing lower upper height node≤4*height+1) := by
  induction height generalizing node base with
  | zero => simp [descriptorVisitsReference]
  | succ height ih =>
    have hb := tree.bounds
    have hp := Nat.two_pow_pos height
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    have tl := tree.2.2.2.2.1
    have tr := tree.2.2.2.2.2
    have bl := tl.bounds
    have br := tr.bounds
    have hl := ih _ _ tl
    have hr := ih _ _ tr
    simp only [descriptorVisitsReference]
    split_ifs with before after full
    · simp
    · simp
    · simp
    · have general : 1+descriptorVisitsReference routing lower upper height (routing.left.view node)+
          descriptorVisitsReference routing lower upper height (routing.right.view node)≤8*(height+1)+1 := by
        by_cases startsAfter : base+2^height≤lower
        · have off := visits_outside routing lower upper height (routing.left.view node) (Or.inl (by omega))
          rw [off];omega
        · by_cases endsBefore : upper≤base+2^height
          · have off := visits_outside routing lower upper height (routing.right.view node) (Or.inr (by omega))
            rw [off];omega
          · have a := hl.2.2 (by omega)
            have b := hr.2.1 (by omega)
            omega
      refine ⟨general,?_,?_⟩
      · intro starts
        by_cases ends : upper≤base+2^height
        · have off := visits_outside routing lower upper height (routing.right.view node) (Or.inr (by omega))
          rw [off]
          have other := hl.2.1 starts
          omega
        · have covered := visits_full routing lower upper height (routing.left.view node) base tl ⟨starts,by omega⟩
          rw [covered]
          have other := hr.2.1 (by omega)
          omega
      · intro finishes
        by_cases starts : base+2^height≤lower
        · have off := visits_outside routing lower upper height (routing.left.view node) (Or.inl (by omega))
          rw [off]
          have other := hr.2.2 (by omega)
          omega
        · have covered := visits_full routing lower upper height (routing.right.view node)
            (base+2^height) tr ⟨by omega,by omega⟩
          rw [covered]
          have other := hl.2.2 (by omega)
          omega

end SSSP.Primitives
