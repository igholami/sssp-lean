import SSSP.Primitives.SFMDescriptorSize

/-! Disjoint interval coverage of descriptors read from the actual routing
columns. This is the partition invariant used by cached node minima. -/
set_option autoImplicit false
namespace SSSP.Primitives

theorem descriptorNodes_members {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (root : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree root base height) (node : Fin nodes)
    (member : node∈descriptorNodesReference routing lower upper height root) :
    ∃ start depth,depth≤height ∧ routing.CompleteTree node start depth ∧
      lower≤start ∧ start+2^depth≤upper ∧ base≤start ∧ start+2^depth≤base+2^height := by
  induction height generalizing root base with
  | zero =>
    have hb := tree.bounds
    simp only [descriptorNodesReference] at member
    split_ifs at member with before after
    · simp at member
    · simp at member
    · have he : node=root := List.mem_singleton.mp member
      subst node
      refine ⟨base,0,le_rfl,tree,?_,?_,le_rfl,le_rfl⟩ <;> omega
  | succ height ih =>
    have hb := tree.bounds
    have hp := Nat.two_pow_pos height
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    simp only [descriptorNodesReference] at member
    split_ifs at member with before after full
    · simp at member
    · simp at member
    · have he : node=root := List.mem_singleton.mp member
      subst node
      exact ⟨base,height+1,le_rfl,tree,by omega,by omega,le_rfl,le_rfl⟩
    · rcases List.mem_append.mp member with ml|mr
      · obtain ⟨start,depth,hd,ht,hl,hu,hb,hend⟩ := ih _ _ tree.2.2.2.2.1 ml
        exact ⟨start,depth,by omega,ht,hl,hu,hb,by omega⟩
      · obtain ⟨start,depth,hd,ht,hl,hu,hb,hend⟩ := ih _ _ tree.2.2.2.2.2 mr
        exact ⟨start,depth,by omega,ht,hl,hu,by omega,by omega⟩

theorem descriptorNodes_cover {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (root : Fin nodes) (base x : ℕ)
    (tree : routing.CompleteTree root base height) :
    (∃ node∈descriptorNodesReference routing lower upper height root,
      (routing.lower.view node).val≤x ∧ x<(routing.upper.view node).val) ↔
      lower≤x ∧ x<upper ∧ base≤x ∧ x<base+2^height := by
  constructor
  · rintro ⟨node,member,hl,hu⟩
    obtain ⟨start,depth,hd,ht,hlow,hhigh,hbase,hend⟩ :=
      descriptorNodes_members routing lower upper height root base tree node member
    have hb := ht.bounds
    omega
  · intro inside
    induction height generalizing root base with
    | zero =>
      have hb := tree.bounds
      have h1 : ¬(routing.upper.view root).val≤lower := by omega
      have h2 : ¬upper≤(routing.lower.view root).val := by omega
      simp only [descriptorNodesReference,if_neg h1,if_neg h2,List.mem_singleton]
      exact ⟨root,rfl,by omega,by omega⟩
    | succ height ih =>
      have hb := tree.bounds
      have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
      have h1 : ¬(routing.upper.view root).val≤lower := by omega
      have h2 : ¬upper≤(routing.lower.view root).val := by omega
      simp only [descriptorNodesReference,if_neg h1,if_neg h2]
      split_ifs with full
      · exact ⟨root,List.mem_singleton_self root,by omega,by omega⟩
      · by_cases left : x<base+2^height
        · obtain ⟨node,member,hl,hu⟩ := ih _ _ tree.2.2.2.2.1 (by omega)
          exact ⟨node,List.mem_append_left _ member,hl,hu⟩
        · obtain ⟨node,member,hl,hu⟩ := ih _ _ tree.2.2.2.2.2 (by omega)
          exact ⟨node,List.mem_append_right _ member,hl,hu⟩

/-- In descriptor order, every node interval ends before the next starts.
Positive subtree widths therefore also imply uniqueness of the covering node. -/
theorem descriptorNodes_disjoint {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (root : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree root base height) :
    (descriptorNodesReference routing lower upper height root).Pairwise
      (fun left right=>(routing.upper.view left).val≤(routing.lower.view right).val) := by
  induction height generalizing root base with
  | zero => simp only [descriptorNodesReference];split_ifs <;> simp
  | succ height ih =>
    simp only [descriptorNodesReference]
    split_ifs with before after full
    · simp
    · simp
    · simp
    · apply List.pairwise_append.mpr
      refine ⟨ih _ _ tree.2.2.2.2.1,ih _ _ tree.2.2.2.2.2,?_⟩
      intro left ml right mr
      obtain ⟨ls,ld,hld,lt,hll,hlh,hlb,hle⟩ :=
        descriptorNodes_members routing lower upper height (routing.left.view root) base tree.2.2.2.2.1 left ml
      obtain ⟨rs,rd,hrd,rt,hrl,hrh,hrb,hre⟩ :=
        descriptorNodes_members routing lower upper height (routing.right.view root) (base+2^height) tree.2.2.2.2.2 right mr
      have lb := lt.bounds
      have rb := rt.bounds
      omega

end SSSP.Primitives
