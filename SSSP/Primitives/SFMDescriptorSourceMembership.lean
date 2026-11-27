import SSSP.Primitives.SFMDescriptorOwnerInvariant
import SSSP.Primitives.SFMDescriptorReadWords
import SSSP.Primitives.SFMDescriptorWorkStream
import SSSP.Primitives.SFMStateDescriptorCorrectness

/-! Both directions of membership between a proved appended node stream and
its actual stored node-word prefix. These are erased correctness bridges. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem ArenaOnlyUpdate.descriptor_read_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after)
    (nodes : List (Fin before.layout.nodes))
    (words : after.arena.contents.words=before.arena.contents.words++nodes.map Fin.val)
    (j : ℕ) (start : before.arena.contents.table.written ≤ j) (readable : j<after.arena.contents.table.written) :
    ∃ node∈nodes,node.val=descriptorNodeWord after j := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  let node := (arena.contents.read ⟨j,lt_of_lt_of_le readable arena.contents.table.written_le⟩ readable).val
  have member:=SFMNodePrefixColumn.appended_read_member before.arena.contents arena.contents nodes words j start readable
  refine ⟨node,member,?_⟩
  rw [descriptorNodeWord,dif_pos readable]
  rfl

theorem ArenaOnlyUpdate.descriptor_member_contains {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    {before after : RegisterDyadicState capacity slots k live} (frame : ArenaOnlyUpdate before after)
    (nodes : List (Fin before.layout.nodes))
    (words : after.arena.contents.words=before.arena.contents.words++nodes.map Fin.val)
    (node : Fin before.layout.nodes) (member : node∈nodes) :
    DescriptorContains after before.arena.contents.table.written nodes.length node.val := by
  rcases frame with ⟨arena,hc,hb,hf,rfl⟩
  obtain ⟨j,inside,value⟩:=List.mem_iff_getElem.mp member
  have read:=descriptorNodeWord_appended (before.withArena arena hc hb hf) before.arena.contents.words nodes words j inside
  rw [SFMNodePrefixColumn.words_length] at read
  refine ⟨before.arena.contents.table.written+j,by omega,by omega,?_⟩
  exact read.trans (congrArg Fin.val value)

end RegisterDyadicState
end SSSP.Primitives
