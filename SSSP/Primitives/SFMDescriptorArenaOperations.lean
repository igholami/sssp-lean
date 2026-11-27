import SSSP.Primitives.RegisterDyadicOperations
import SSSP.Primitives.SFMNodePrefixOperations

/-! Descriptor endpoints are scalar columns. Extending the contents groups an
already produced prefix with those handles; storing endpoints writes both
actual cells, including their addresses and subroutine calls. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDescriptorArena

@[inline] def extended {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live)
    (contents : SFMNodePrefixColumn capacity words nodes live)
    (grown : arena.contents.table.written≤contents.table.written) :
    RegisterDescriptorArena capacity k nodes words live := {
  arena with contents := contents
             interval := by
               intro i hi
               exact ⟨(arena.interval i hi).1,(arena.interval i hi).2.trans grown⟩ }

@[inline] def store {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    Comp (RegisterDescriptorArena capacity k nodes words live) := by
  let begins := Comp.invoke fun _=>arena.begin.write id start
  let finishes := Comp.invoke fun _=>arena.finish.write id finish
  have valid : ∀ j : Fin k,(begins.val.view j).val≤(finishes.val.view j).val ∧
      (finishes.val.view j).val≤arena.contents.table.written := by
    intro j
    by_cases he : id=j
    · subst j
      simp only [begins,finishes,Comp.invoke_val,SFMHandleColumn.write_same]
      exact ⟨ordered,readable⟩
    · simp only [begins,finishes,Comp.invoke_val,SFMHandleColumn.write_other _ _ _ _ he]
      exact arena.interval j.val j.isLt
  exact {
    val := { arena with begin := begins.val
                        finish := finishes.val
                        interval := fun j hj=>valid ⟨j,hj⟩ }
    trace := begins.trace++finishes.trace }

theorem store_cost {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    (arena.store id start finish ordered readable).cost=10 := by
  simp only [store,Comp.cost,List.length_append]
  change (Comp.invoke fun _=>arena.begin.write id start).cost+
    (Comp.invoke fun _=>arena.finish.write id finish).cost=10
  rw [Comp.invoke_cost,Comp.invoke_cost,SFMHandleColumn.write_cost,SFMHandleColumn.write_cost]

@[simp] theorem store_contents {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    (arena.store id start finish ordered readable).val.contents=arena.contents := rfl

@[simp] theorem store_begin_span {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    (arena.store id start finish ordered readable).val.begin.table.span=arena.begin.table.span := rfl

@[simp] theorem store_finish_span {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    (arena.store id start finish ordered readable).val.finish.table.span=arena.finish.table.span := rfl

theorem store_begin_at {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    ((arena.store id start finish ordered readable).val.begin.view id)=start := by
  exact SFMHandleColumn.write_same _ _ _

theorem store_finish_at {capacity k nodes words : ℕ} {live : List (ScalarSpan capacity)}
    (arena : RegisterDescriptorArena capacity k nodes words live) (id : Fin k)
    (start finish : Fin (words+1)) (ordered : start.val≤finish.val)
    (readable : finish.val≤arena.contents.table.written) :
    ((arena.store id start finish ordered readable).val.finish.view id)=finish := by
  exact SFMHandleColumn.write_same _ _ _

end RegisterDescriptorArena
end SSSP.Primitives
