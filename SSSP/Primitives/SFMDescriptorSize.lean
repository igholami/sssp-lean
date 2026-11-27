import SSSP.Primitives.SFMDescriptorCorrectness

/-! The paper's dyadic interval size argument for descriptors retained by the
physical builder: each side of the interval follows only one boundary path. -/
set_option autoImplicit false
namespace SSSP.Primitives
namespace DyadicRoutingColumns

theorem CompleteTree.bounds {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    {routing : DyadicRoutingColumns capacity nodes padded live} {node : Fin nodes} {base height : ℕ}
    (tree : routing.CompleteTree node base height) :
    (routing.lower.view node).val=base ∧ (routing.upper.view node).val=base+2^height := by
  cases height with
  | zero => exact tree
  | succ height => exact ⟨tree.1,tree.2.1⟩

end DyadicRoutingColumns

theorem descriptorNodes_outside {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes)
    (outside : (routing.upper.view node).val≤lower ∨ upper≤(routing.lower.view node).val) :
    descriptorNodesReference routing lower upper height node=[] := by
  cases height <;> rcases outside with before|after <;> simp_all [descriptorNodesReference]

theorem descriptorNodes_full {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (inside : lower≤base ∧ base+2^height≤upper) :
    descriptorNodesReference routing lower upper height node=[node] := by
  have hb := tree.bounds
  have hp := Nat.two_pow_pos height
  cases height <;> simp only [descriptorNodesReference] <;>
    split_ifs <;> first | rfl | omega

/-- General intervals have at most two boundary paths; intervals extending to
one end of the subtree have at most one. -/
theorem descriptorNodes_length {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height) :
    (descriptorNodesReference routing lower upper height node).length≤2*height+1 ∧
    (lower≤base → (descriptorNodesReference routing lower upper height node).length≤height+1) ∧
    (base+2^height≤upper → (descriptorNodesReference routing lower upper height node).length≤height+1) := by
  induction height generalizing node base with
  | zero =>
    simp only [descriptorNodesReference]
    split_ifs <;> simp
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
    simp only [descriptorNodesReference]
    split_ifs with before after full
    · simp
    · simp
    · simp
    · simp only [List.length_append]
      have general : (descriptorNodesReference routing lower upper height (routing.left.view node)).length+
          (descriptorNodesReference routing lower upper height (routing.right.view node)).length≤2*(height+1)+1 := by
        by_cases startsAfter : base+2^height≤lower
        · have off := descriptorNodes_outside routing lower upper height (routing.left.view node)
            (Or.inl (by omega))
          rw [off,List.length_nil,zero_add]
          omega
        · by_cases endsBefore : upper≤base+2^height
          · have off := descriptorNodes_outside routing lower upper height (routing.right.view node)
              (Or.inr (by omega))
            rw [off,List.length_nil,add_zero]
            omega
          · have a := hl.2.2 (by omega)
            have b := hr.2.1 (by omega)
            omega
      refine ⟨general,?_,?_⟩
      · intro starts
        by_cases ends : upper≤base+2^height
        · have off := descriptorNodes_outside routing lower upper height (routing.right.view node)
            (Or.inr (by omega))
          rw [off,List.length_nil,add_zero]
          exact (hl.2.1 starts).trans (by omega)
        · have covered := descriptorNodes_full routing lower upper height (routing.left.view node) base tl ⟨starts,by omega⟩
          rw [covered,List.length_singleton]
          have other := hr.2.1 (by omega)
          omega
      · intro finishes
        by_cases starts : base+2^height≤lower
        · have off := descriptorNodes_outside routing lower upper height (routing.left.view node)
            (Or.inl (by omega))
          rw [off,List.length_nil,zero_add]
          have other := hr.2.2 (by omega)
          omega
        · have covered := descriptorNodes_full routing lower upper height (routing.right.view node)
            (base+2^height) tr ⟨by omega,by omega⟩
          rw [covered,List.length_singleton]
          have other := hl.2.2 (by omega)
          omega

/-- A descriptor uses only the initialized cells it appends. The reserved
capacity bound follows from the proved two-boundary-path size lemma. -/
theorem buildRegisterDescriptor_success {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (column : SFMNodePrefixColumn capacity reserved nodes live)
    (space : column.table.written+(2*height+1) ≤ reserved) :
    ∃ updated,(buildRegisterDescriptor routing lower upper (height+1) node column).val=some updated ∧
      updated.table.written≤column.table.written+(2*height+1) ∧ updated.table.span=column.table.span := by
  have count := (descriptorNodes_length routing lower upper height node base tree).1
  obtain ⟨updated,hu,hw,hs⟩ := appendDescriptorReference_success column
    (descriptorNodesReference routing lower upper height node) (by omega)
  refine ⟨updated,?_,by omega,hs⟩
  rw [buildRegisterDescriptor_reference routing lower upper height node base tree column]
  exact hu

end SSSP.Primitives
