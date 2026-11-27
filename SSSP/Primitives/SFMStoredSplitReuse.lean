import SSSP.Primitives.SFMStoredDyadicInjectivity

/-! Transfer the paper's split argument back to actual stored cache rows.
Every newly selected row is either an old selected row, or lies inside the
single straddling node and has strictly smaller dyadic level. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives

theorem storedDescriptor_split_reuse {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (routing : DyadicRoutingColumns capacity nodes padded live) (root : Fin nodes)
    (height idx lower cut upper : ℕ) (tree : routing.CompleteTree root (idx*2^height) height)
    (leftNonempty : lower < cut) (rightNonempty : cut < upper) :
    (∀ node∈descriptorNodesReference routing lower cut height root ++ descriptorNodesReference routing cut upper height root,
      node∈descriptorNodesReference routing lower upper height root) ∨
    (∃ old∈descriptorNodesReference routing lower upper height root,
      (routing.lower.view old).val < cut ∧ cut < (routing.upper.view old).val ∧
      ∀ node∈descriptorNodesReference routing lower cut height root ++ descriptorNodesReference routing cut upper height root,
        node∈descriptorNodesReference routing lower upper height root ∨
          ((routing.lower.view old).val ≤ (routing.lower.view node).val ∧
            (routing.upper.view node).val ≤ (routing.upper.view old).val ∧
            (storedDyadicNode routing node).level < (storedDyadicNode routing old).level)) := by
  have mapOld:=storedDescriptorNodes_eq routing root height idx lower upper tree
  have mapLeft:=storedDescriptorNodes_eq routing root height idx lower cut tree
  have mapRight:=storedDescriptorNodes_eq routing root height idx cut upper tree
  have oldPhysical : ∀ node lower' upper',node∈descriptorNodesReference routing lower' upper' height root →
      storedDyadicNode routing node∈dyadicDecompFrom height idx lower upper →
      node∈descriptorNodesReference routing lower upper height root := by
    intro node lower' upper' member oldGhost
    rw [←mapOld] at oldGhost
    obtain ⟨other,otherMember,same⟩:=List.mem_map.mp oldGhost
    have equal:=storedDescriptorNodes_injective routing root node other height idx lower' upper' lower upper
      tree member otherMember same.symm
    simpa only [equal] using otherMember
  rcases dyadicDecompFrom_split height idx lower upper cut leftNonempty rightNonempty with boundary|straddling
  · left
    intro node member
    rcases List.mem_append.mp member with member|member
    · apply oldPhysical node lower cut member
      have ghostMember : storedDyadicNode routing node∈dyadicDecompFrom height idx lower cut := by
        rw [←mapLeft]
        exact List.mem_map.mpr ⟨node,member,rfl⟩
      rw [boundary.1]
      exact List.mem_append_left _ ghostMember
    · apply oldPhysical node cut upper member
      have ghostMember : storedDyadicNode routing node∈dyadicDecompFrom height idx cut upper := by
        rw [←mapRight]
        exact List.mem_map.mpr ⟨node,member,rfl⟩
      rw [boundary.1]
      exact List.mem_append_right _ ghostMember
  · right
    obtain ⟨ghost,oldMember,before,after,leftLevels,rightLevels,leftReuse,rightReuse⟩:=straddling
    rw [←mapOld] at oldMember
    obtain ⟨old,oldMember,oldEq⟩:=List.mem_map.mp oldMember
    have oldGeometry:=storedDescendant_ghost_bounds routing root old height idx tree
      (routing.descriptorNodes_descendant root old lower upper height oldMember)
    have oldLower : ghost.lo=(routing.lower.view old).val := by rw [←oldEq];exact oldGeometry.1
    have oldUpper : ghost.hi=(routing.upper.view old).val := by rw [←oldEq];exact oldGeometry.2
    refine ⟨old,oldMember,by omega,by omega,?_⟩
    intro node member
    rcases List.mem_append.mp member with member|member
    · have ghostMember : storedDyadicNode routing node∈dyadicDecompFrom height idx lower cut := by
        rw [←mapLeft]
        exact List.mem_map.mpr ⟨node,member,rfl⟩
      rcases leftReuse _ ghostMember with reused|exposed
      · exact Or.inl (oldPhysical node lower cut member reused)
      · have geometry:=storedDescendant_ghost_bounds routing root node height idx tree
          (routing.descriptorNodes_descendant root node lower cut height member)
        have bounds:=dyadicDecompFrom_interval_bounds ghost.level ghost.idx ghost.lo cut _ exposed
        have level:=leftLevels _ exposed
        rw [←oldEq] at level
        exact Or.inr ⟨by omega,by omega,level⟩
    · have ghostMember : storedDyadicNode routing node∈dyadicDecompFrom height idx cut upper := by
        rw [←mapRight]
        exact List.mem_map.mpr ⟨node,member,rfl⟩
      rcases rightReuse _ ghostMember with reused|exposed
      · exact Or.inl (oldPhysical node cut upper member reused)
      · have geometry:=storedDescendant_ghost_bounds routing root node height idx tree
          (routing.descriptorNodes_descendant root node cut upper height member)
        have bounds:=dyadicDecompFrom_interval_bounds ghost.level ghost.idx cut ghost.hi _ exposed
        have level:=rightLevels _ exposed
        rw [←oldEq] at level
        exact Or.inr ⟨by omega,by omega,level⟩

end SSSP.Primitives
