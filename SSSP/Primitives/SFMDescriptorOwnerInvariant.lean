import SSSP.Primitives.SFMOwnerWordUpdate
import SSSP.Primitives.SFMDescriptorWordInvariant

/-! Exact owner assignment by the physical descriptor fold. A node receives
this component's owner precisely when its stored handle occurs in the visited
prefix interval. All other owner words retain their previous value. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
namespace RegisterDyadicState

def DescriptorContains {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (cursor count node : ℕ) : Prop :=
  ∃ j,cursor≤j ∧ j<cursor+count ∧ descriptorNodeWord state j=node

theorem OwnerOnlyUpdate.descriptorContains {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : OwnerOnlyUpdate before after)
    (cursor count node : ℕ) : DescriptorContains after cursor count node↔DescriptorContains before cursor count node := by
  rcases frame with ⟨owners,span,rfl⟩
  rfl

theorem descriptorContains_step {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (cursor count node : ℕ) (positive : 0<count) :
    DescriptorContains state cursor count node↔descriptorNodeWord state cursor=node ∨
      DescriptorContains state (cursor+1) (count-1) node := by
  unfold DescriptorContains
  constructor
  · rintro ⟨j,lower,upper,value⟩
    by_cases same : j=cursor
    · subst j;exact Or.inl value
    · exact Or.inr ⟨j,by omega,by omega,value⟩
  · rintro (value|⟨j,lower,upper,value⟩)
    · exact ⟨cursor,le_rfl,by omega,value⟩
    · exact ⟨j,by omega,by omega,value⟩

theorem foldDescriptorNodes_ownerWord {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (cursor remaining : ℕ) (best : Option (RegisterKeyEntry k))
    (bounded : cursor+remaining≤state.arena.contents.table.written) (target : ℕ) :
    ownerWord (state.foldDescriptorNodes id cursor remaining best bounded).val.1 target=
      if DescriptorContains state cursor remaining target then id.val else ownerWord state target := by
  classical
  rw [foldDescriptorNodes]
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  by_cases stop : decide (remaining=0)=true
  · rw [dif_pos stop]
    have zero : remaining=0 := of_decide_eq_true stop
    have empty : ¬DescriptorContains state cursor remaining target := by
      rintro ⟨j,lower,upper,_⟩;omega
    simp only [Comp.pure_val,if_neg empty]
  · rw [dif_neg stop]
    have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    have readable : cursor<state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    let owners := (state.nodeOwner.write node id).val
    let updated := state.withNodeOwners owners (SFMHandleColumn.write_span _ _ _)
    let nextBest := (foldCachedMinimum best (state.nodeMinimum.read node).val).val
    have room : cursor+1+(remaining-1)≤updated.arena.contents.table.written := by
      change cursor+1+(remaining-1)≤state.arena.contents.table.written;omega
    change ownerWord (updated.foldDescriptorNodes id (cursor+1) (remaining-1) (some nextBest) room).val.1 target=_
    rw [foldDescriptorNodes_ownerWord]
    have frame : OwnerOnlyUpdate state updated := ⟨owners,SFMHandleColumn.write_span _ _ _,rfl⟩
    have contains := frame.descriptorContains (cursor+1) (remaining-1) target
    have word : node.val=descriptorNodeWord state cursor := by
      simp only [descriptorNodeWord,dif_pos readable,descriptorNodeAt,node,index]
    have stored : ownerWord updated target=if node.val=target then id.val else ownerWord state target :=
      state.storeOwner_word node id target
    rw [stored]
    have splitRange := state.descriptorContains_step cursor remaining target positive
    by_cases tail : DescriptorContains state (cursor+1) (remaining-1) target
    · simp only [if_pos (contains.mpr tail),if_pos (splitRange.mpr (Or.inr tail))]
    · rw [if_neg (fun h=>tail (contains.mp h))]
      by_cases head : node.val=target
      · rw [if_pos head,if_pos (splitRange.mpr (Or.inl (word.symm.trans head)))]
      · have absent : ¬DescriptorContains state cursor remaining target := by
          intro h;rcases splitRange.mp h with h|h
          · exact head (word.trans h)
          · exact tail h
        rw [if_neg head,if_neg absent]
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
