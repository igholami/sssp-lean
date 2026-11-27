import SSSP.Primitives.SFMInitializedComponentMinimum
import SSSP.Primitives.SFMDescriptorMemberOriginEstablishment
import SSSP.Primitives.SFMFinishedDescriptorOwner
import SSSP.Primitives.SFMMemberFrame

/-! Every covered key position receives a valid physical node pointer/minimum
from the executed complete-component initializer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem initializeComponent_owner {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1) ≤ state.arenaCapacity)
    (nonempty : id.val < high.val) (starts : base ≤ id.val) (ends : high.val ≤ base+2^height)
    (i : Fin slots) (lower : id.val ≤ i.val) (upper : i.val < high.val)
    (finished : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root fuel tree fuel_eq).val=some finished) :
    (finished.descId i).val=id := by
  obtain ⟨extended,appendRun,arenaFrame,words,beginAt,finishAt⟩ :=
    state.appendDescriptor_result id root id.val high.val fuel tree fuel_eq space
  obtain ⟨validExtended,validRun,bounded,valid⟩ :=
    state.appendDescriptor_valid_result id root id.val high.val fuel tree fuel_eq space (by omega)
  have same : validExtended=extended := Option.some.inj (validRun.symm.trans appendRun)
  subst validExtended
  obtain ⟨sameExtended,sameRun,_,nonemptyDescriptor⟩ :=
    state.appendDescriptor_nonempty_result id root id.val high.val fuel tree fuel_eq space nonempty starts ends
  have same : sameExtended=extended := Option.some.inj (sameRun.symm.trans appendRun)
  subst sameExtended
  let cursor := state.arena.contents.table.written
  let count := extended.arena.contents.table.written-cursor
  have lengths := congrArg List.length words
  simp only [SFMNodePrefixColumn.words_length,List.length_append,List.length_map] at lengths
  have countEq : count=(descriptorNodesReference state.layout.routing id.val high.val height root).length := by dsimp only [count,cursor];omega
  obtain ⟨geometryBound,inside,covers⟩ := appendedDescriptor_geometry state extended arenaFrame root
    id.val high.val height base tree starts ends words
  have insideActual : DescriptorRangeInside extended id.val high.val cursor count bounded := by
    intro j hj hi
    apply inside j hj
    omega
  have coversActual : DescriptorRangeCovers extended id.val high.val cursor count bounded := by
    intro i hil hiu
    obtain ⟨j,hj,hi,hl,hu⟩:=covers i hil hiu
    exact ⟨j,hj,by omega,hl,hu⟩
  obtain ⟨refreshed,refreshRun,refreshFrame⟩ := extended.refreshDescriptorNodes_success id.val high.val cursor count bounded valid
  have established := extended.refreshDescriptorNodes_establishes_member_origin id.val high.val cursor count bounded valid
    insideActual i (coversActual i lower upper) refreshed refreshRun
  have startEq : (refreshed.arena.begin.view id).val=cursor := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    exact beginAt
  have endEq : (refreshed.arena.finish.view id).val=cursor+count := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    change (extended.arena.finish.view id).val=cursor+count
    rw [finishAt]
    dsimp only [count,cursor]
    omega
  have widthEq : (refreshed.arena.finish.view id).val-(refreshed.arena.begin.view id).val=count := by omega
  have contains : DescriptorContains refreshed (refreshed.arena.begin.view id).val
      ((refreshed.arena.finish.view id).val-(refreshed.arena.begin.view id).val) (refreshed.nodeOf.view i).val := by
    rw [widthEq,startEq]
    exact (refreshFrame.descriptorContains cursor count (refreshed.nodeOf.view i).val).mpr established
  have growth : state.arena.contents.table.written ≤ extended.arena.contents.table.written := by omega
  simp only [initializeComponent,rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
  rw [appendRun] at run
  simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
    decide_eq_true growth,dite_true,Comp.wordSub_val,Comp.bind_val',Comp.invoke_val] at run
  rw [refreshRun] at run
  have finishRun : (refreshed.finishDescriptor id high).val=some finished := run
  exact refreshed.finishDescriptor_owner id high i finished finishRun contains

end RegisterDyadicState
end SSSP.Primitives
