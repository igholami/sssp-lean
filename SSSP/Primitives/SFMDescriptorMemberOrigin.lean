import SSSP.Primitives.SFMDescriptorNodeMemberInvariant
import SSSP.Primitives.SFMDescriptorOwnerInvariant

/-! A physical refresh either preserves a position's pointer or writes a node
handle read from the actual visited descriptor stream. No other pointer is
introduced. This provenance connects the later owner stores to key lookup. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_member_origin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ) (i : Fin slots)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    (updated.val.nodeOf.view i).val=(state.nodeOf.view i).val ∨ (updated.val.nodeOf.view i).val=node.val := by
  unfold refreshDescriptorNode at run
  repeat' first
    | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
        Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,SFMHandleColumn.read_val,Comp.pure_val] at run
    | split_ifs at run
  all_goals cases run
  all_goals first
    | exact Or.inl rfl
    | rw [refreshNode_member]
      split_ifs <;> first | exact Or.inr rfl | exact Or.inl rfl

theorem NodeColumnsUpdate.descriptorContains {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : NodeColumnsUpdate before after)
    (cursor count node : ℕ) : DescriptorContains after cursor count node↔DescriptorContains before cursor count node := by
  rcases frame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
  rfl

theorem refreshDescriptorNodes_member_origin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining ≤ state.arena.contents.table.written) (i : Fin slots)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated) :
    (updated.nodeOf.view i).val=(state.nodeOf.view i).val ∨
      DescriptorContains state cursor remaining (updated.nodeOf.view i).val := by
  rw [refreshDescriptorNodes] at run
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val] at run
  split_ifs at run with stop
  · cases run
    exact Or.inl rfl
  · have positive : 0 < remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    have readable : cursor < state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    simp only [Comp.bind_val',Comp.invoke_val] at run
    split at run
    · simp only [Comp.pure_val,reduceCtorEq] at run
    · rename_i next equation
      have stepRun : (state.refreshDescriptorNode node clipLower clipUpper).val=some next := by
        simpa only [Comp.branchValue_val] using equation
      have frame := state.refreshDescriptorNode_update node clipLower clipUpper next stepRun
      have first := state.refreshDescriptorNode_member_origin node clipLower clipUpper i next stepRun
      simp only [Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val,Comp.invoke_val] at run
      have tail := refreshDescriptorNodes_member_origin next.val clipLower clipUpper (cursor+1) (remaining-1) _ i updated run
      rcases tail with unchanged|visited
      · rcases first with unchangedFirst|head
        · exact Or.inl (unchanged.trans unchangedFirst)
        · apply Or.inr
          refine ⟨cursor,le_rfl,by omega,?_⟩
          have word : descriptorNodeWord state cursor=node.val := by
            simp only [descriptorNodeWord,dif_pos readable,descriptorNodeAt,node,index]
          exact word.trans (unchanged.trans head).symm
      · have before := (frame.descriptorContains (cursor+1) (remaining-1) (updated.nodeOf.view i).val).mp visited
        obtain ⟨j,hj,hi,value⟩:=before
        exact Or.inr ⟨j,by omega,by omega,value⟩
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
