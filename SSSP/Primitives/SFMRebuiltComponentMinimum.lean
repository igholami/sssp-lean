import SSSP.Primitives.SFMComponentInitializationSuccess
import SSSP.Primitives.SFMComponentPrefixGrowth
import SSSP.Primitives.SFMDescriptorIntervalGeometry
import SSSP.Primitives.SFMDescriptorMixedMinimum
import SSSP.Primitives.SFMDescriptorFinishedMinimum

/-! The fully executed component initializer installs an attained minimum of
its original key interval. Every cached node minimum is first established by
actual scans; the final descriptor minimum is the actual fold/store result. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem rebuildComponent_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (space : state.arena.contents.table.written+(2*height+1) ≤ state.arenaCapacity)
    (nonempty : id.val < high.val) (starts : base ≤ id.val) (ends : high.val ≤ base+2^height)
    (cached : ∀ node∈descriptorNodesReference state.layout.routing id.val high.val height root,
      ¬(clipLower ≤ (state.layout.lower.view node).val ∧ (state.layout.upper.view node).val ≤ clipUpper) →
      NodeMinimumCorrect state node) :
    ∃ finished,(state.rebuildComponent id high root fuel tree fuel_eq clipLower clipUpper).val=some finished ∧
      (finished.descriptorHigh.view id)=high ∧
      (∃ i : Fin slots,id.val ≤ i.val ∧ i.val < high.val ∧
        (finished.descriptorMinimum.entry id).denote=(state.keys.entry i).denote) ∧
      (∀ i : Fin slots,id.val ≤ i.val → i.val < high.val →
        (finished.descriptorMinimum.entry id).denote ≤ (state.keys.entry i).denote) := by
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
  have cachedActual : ∀ j (hj : cursor ≤ j) (hi : j < cursor+count),
      ¬(clipLower ≤ (extended.layout.lower.view (descriptorNodeAt extended j (by omega))).val ∧
        (extended.layout.upper.view (descriptorNodeAt extended j (by omega))).val ≤ clipUpper) →
      NodeMinimumWordCorrect extended (descriptorNodeWord extended j) := by
    rcases arenaFrame with ⟨arena,hc,hb,hf,rfl⟩
    intro j hj hi notExposed
    have boundLocal : cursor+count ≤ arena.contents.table.written := bounded
    have readable : j<arena.contents.table.written := by omega
    have readAfter : j<(state.withArena arena hc hb hf).arena.contents.table.written := readable
    let node := (arena.contents.read ⟨j,lt_of_lt_of_le readable arena.contents.table.written_le⟩ readable).val
    have member := SFMNodePrefixColumn.appended_read_member state.arena.contents arena.contents
      (descriptorNodesReference state.layout.routing id.val high.val height root) words j hj readable
    have known : NodeMinimumCorrect state node := cached node member notExposed
    unfold NodeMinimumWordCorrect
    rw [descriptorNodeWord,dif_pos readAfter]
    intro bound
    change NodeMinimumCorrect state node
    exact known
  obtain ⟨refreshed,refreshRun,refreshFrame⟩ := extended.refreshDescriptorNodes_success clipLower clipUpper cursor count bounded valid
  have established := extended.refreshDescriptorNodes_mixed_minima clipLower clipUpper cursor count bounded
    valid cachedActual refreshed refreshRun
  have refreshedBound : cursor+count ≤ refreshed.arena.contents.table.written := by
    rw [refreshFrame.prefix_length]
    exact bounded
  have insideRefreshed := refreshFrame.rangeInside id.val high.val cursor count bounded refreshedBound insideActual
  have coversRefreshed := refreshFrame.rangeCovers id.val high.val cursor count bounded refreshedBound coversActual
  have startEq : (refreshed.arena.begin.view id).val=cursor := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    exact beginAt
  have endEq : (refreshed.arena.finish.view id).val=cursor+count := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    change (extended.arena.finish.view id).val=cursor+count
    rw [finishAt]
    dsimp only [count,cursor]
    omega
  have nonemptyRefreshed : (refreshed.arena.begin.view id).val < (refreshed.arena.finish.view id).val := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    exact nonemptyDescriptor
  have correct : ∀ j (hj : (refreshed.arena.begin.view id).val ≤ j) (hi : j < (refreshed.arena.finish.view id).val),
      NodeMinimumCorrect refreshed (descriptorNodeAt refreshed j (by have h:=refreshed.descriptorFinish_le id;omega)) := by
    intro j hj hi
    have lower : cursor ≤ j := by rw [startEq] at hj;exact hj
    have upper : j < cursor+count := by rw [endEq] at hi;exact hi
    have minimum := established j lower upper
    rw [←refreshFrame.descriptorNodeWord j] at minimum
    have readable : j < refreshed.arena.contents.table.written := by omega
    simp only [descriptorNodeWord,dif_pos readable] at minimum
    exact minimum _
  obtain ⟨finished,finishRun,highEq,attained,minimum⟩ := refreshed.finishDescriptor_interval_minimum id high id.val high.val
    nonemptyRefreshed correct
    (by intro j hj hi;apply insideRefreshed j  <;> omega)
    (by
      intro i hil hiu
      obtain ⟨j,hj,hi,hl,hu⟩:=coversRefreshed i hil hiu
      exact ⟨j,by omega,by omega,hl,hu⟩)
  have keysEq : refreshed.keys=state.keys := by
    rcases refreshFrame with ⟨minimum,members,hf,hp,hn,hi,hm,rfl⟩
    rcases arenaFrame with ⟨arena,hc,hb,hf,rfl⟩
    rfl
  rw [keysEq] at attained minimum
  refine ⟨finished,?_,highEq,attained,minimum⟩
  have growth : state.arena.contents.table.written ≤ extended.arena.contents.table.written := by omega
  simp only [initializeComponent,rebuildComponent,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,
    Comp.bind_val',Comp.invoke_val,Comp.branchValue_val]
  rw [appendRun]
  simp only [Comp.bindCertified_val,Comp.wordLe_val,Comp.branchValue_val,
    decide_eq_true growth,dite_true,Comp.wordSub_val,Comp.bind_val',Comp.invoke_val]
  rw [refreshRun]
  exact finishRun

end RegisterDyadicState
end SSSP.Primitives
