import SSSP.Primitives.SFMStateDescriptor
import SSSP.Primitives.SFMDescriptorWords
import SSSP.Primitives.SFMDescriptorCoverage

/-! Exact retained-prefix and endpoint results of the actual descriptor
installation. The witness frame contains the arrays computed by that run.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

def ArenaOnlyUpdate {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (before after : RegisterDyadicState capacity slots k live) : Prop :=
  ∃ arena : RegisterDescriptorArena capacity slots before.layout.nodes before.arenaCapacity live,
    ∃ contentsSpan : arena.contents.table.span=before.arena.contents.table.span,
    ∃ beginSpan : arena.begin.table.span=before.arena.begin.table.span,
    ∃ finishSpan : arena.finish.table.span=before.arena.finish.table.span,
      after=before.withArena arena contentsSpan beginSpan finishSpan

theorem appendDescriptor_result {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity) :
    ∃ updated,(state.appendDescriptor id root lower upper fuel tree fuel_eq).val=some updated ∧
      ArenaOnlyUpdate state updated ∧
      updated.arena.contents.words=state.arena.contents.words++
        (descriptorNodesReference state.layout.routing lower upper height root).map Fin.val ∧
      (updated.arena.begin.view id).val=state.arena.contents.table.written ∧
      (updated.arena.finish.view id).val=updated.arena.contents.table.written := by
  subst fuel
  obtain ⟨contents,run,growth,sameSpan⟩:=buildRegisterDescriptor_success state.layout.routing lower upper height root base tree state.arena.contents space
  have properties:=buildRegisterDescriptor_properties state.layout.routing lower upper height root base tree state.arena.contents contents run
  have reference : appendDescriptorReference state.arena.contents
      (descriptorNodesReference state.layout.routing lower upper height root)=some contents := by
    rw [←buildRegisterDescriptor_reference state.layout.routing lower upper height root base tree state.arena.contents]
    exact run
  have words:=appendDescriptorReference_words state.arena.contents contents _ reference
  let extended:=state.arena.extended contents properties.2
  let first : Fin (state.arenaCapacity+1) := ⟨state.arena.contents.table.written,by have h:=state.arena.contents.table.written_le;omega⟩
  let last : Fin (state.arenaCapacity+1) := ⟨contents.table.written,by have h:=contents.table.written_le;omega⟩
  let installed:=(extended.store id first last properties.2 (by exact le_rfl)).val
  have hc : installed.contents.table.span=state.arena.contents.table.span := by
    rw [RegisterDescriptorArena.store_contents]
    exact properties.1
  have hb : installed.begin.table.span=state.arena.begin.table.span := by
    rw [RegisterDescriptorArena.store_begin_span]
    rfl
  have hf : installed.finish.table.span=state.arena.finish.table.span := by
    rw [RegisterDescriptorArena.store_finish_span]
    rfl
  let updated:=state.withArena installed hc hb hf
  refine ⟨updated,?_,⟨installed,hc,hb,hf,rfl⟩,?_,?_,?_⟩
  · unfold appendDescriptor
    simp only [Comp.bindCertified_val]
    split
    · have equality : (none : Option (SFMNodePrefixColumn capacity state.arenaCapacity state.layout.nodes live))=
          (Comp.branchValue (Comp.invoke fun _=>buildRegisterDescriptor state.layout.routing lower upper (height+1) root state.arena.contents).val).val := by assumption
      simp only [Comp.branchValue_val,Comp.invoke_val,run,reduceCtorEq] at equality
    · rename_i _ _ _ actual _ _ _
      have equality : some actual=
          (Comp.branchValue (Comp.invoke fun _=>buildRegisterDescriptor state.layout.routing lower upper (height+1) root state.arena.contents).val).val := by assumption
      have same : actual=contents := Option.some.inj (by simpa only [Comp.branchValue_val,Comp.invoke_val,run] using equality)
      subst actual
      rfl
  · exact words
  · exact congrArg Fin.val (RegisterDescriptorArena.store_begin_at extended id first last properties.2 (by exact le_rfl))
  · exact congrArg Fin.val (RegisterDescriptorArena.store_finish_at extended id first last properties.2 (by exact le_rfl))

/-- A nonempty query interval inside the completed tree yields a nonempty
physical descriptor, so the subsequent cached-minimum fold cannot fail. -/
theorem appendDescriptor_nonempty_result {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1)≤state.arenaCapacity)
    (nonempty : lower<upper) (starts : base≤lower) (ends : upper≤base+2^height) :
    ∃ updated,(state.appendDescriptor id root lower upper fuel tree fuel_eq).val=some updated ∧
      ArenaOnlyUpdate state updated ∧
      (updated.arena.begin.view id).val<(updated.arena.finish.view id).val := by
  obtain ⟨node,member,_,_⟩ := (descriptorNodes_cover state.layout.routing lower upper height root base lower tree).mpr
    ⟨le_rfl,nonempty,starts,by omega⟩
  have positive : 0<(descriptorNodesReference state.layout.routing lower upper height root).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem member)
  obtain ⟨updated,run,frame,words,beginAt,finishAt⟩ :=
    appendDescriptor_result state id root lower upper fuel tree fuel_eq space
  have lengthEq := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengthEq
  exact ⟨updated,run,frame,by omega⟩

end RegisterDyadicState
end SSSP.Primitives
