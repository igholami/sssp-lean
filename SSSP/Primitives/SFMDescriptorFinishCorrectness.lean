import SSSP.Primitives.SFMDescriptorInstall
import SSSP.Primitives.SFMMinimumFoldSpec

/-! A nonempty readable descriptor finishes using the registered minimum
actually returned by its owner fold. There is no fallback mathematical key.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem finishDescriptor_success {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (nonempty : (state.arena.begin.view id).val<(state.arena.finish.view id).val) :
    ∃ finished,(state.finishDescriptor id high).val=some finished := by
  let start := (state.arena.begin.view id).val
  let finish := (state.arena.finish.view id).val
  let width := finish-start
  have positive : 0<width := by dsimp only [width,start,finish];omega
  have bounded : start+width≤state.arena.contents.table.written := by
    have valid:=state.arena.interval id.val id.isLt
    change start≤finish ∧ finish≤state.arena.contents.table.written at valid
    dsimp only [width]
    omega
  obtain ⟨best,found,witness,lower⟩:=foldDescriptorNodes_minimum_spec state id start width positive bounded
  let folded := (state.foldDescriptorNodes id start width none bounded).val
  refine ⟨(folded.1.storeDescriptorCache id high best).val,?_⟩
  simp only [finishDescriptor,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.wordSub_val,Comp.bind_val',Comp.branchValue_val]
  change (match folded.2 with
    | none=>Comp.pure none
    | some best=>Comp.bind (folded.1.storeDescriptorCache id high best) (fun installed=>Comp.pure (some installed))).val=_
  change folded.2=some best at found
  rw [found]
  rfl

theorem finishDescriptor_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1)) :
    (state.finishDescriptor id high).cost≤
      62*((state.arena.finish.view id).val-(state.arena.begin.view id).val)+43 := by
  let start := (state.arena.begin.view id).val
  let finish := (state.arena.finish.view id).val
  let width := finish-start
  have bounded : start+width≤state.arena.contents.table.written := by
    have valid:=state.arena.interval id.val id.isLt
    change start≤finish ∧ finish≤state.arena.contents.table.written at valid
    dsimp only [width]
    omega
  let run:=state.foldDescriptorNodes id start width none bounded
  let folded:=run.val
  have foldBound:=foldDescriptorNodes_cost state id start width none bounded
  have rest : (match folded.2 with
      | none=>Comp.pure none
      | some best=>Comp.bind (folded.1.storeDescriptorCache id high best)
        (fun installed=>Comp.pure (some installed))).cost≤28 := by
    cases folded.2 with
    | none => simp
    | some best =>
      simp only [Comp.bind_cost',Comp.pure_cost,Nat.add_zero]
      exact storeDescriptorCache_cost _ _ _ _
  simp only [finishDescriptor,Comp.bindCertified_cost,Comp.invoke_cost,SFMHandleColumn.read_cost,
    Comp.invoke_val,SFMHandleColumn.read_val,Comp.wordSub_cost,Comp.wordSub_val,
    Comp.bind_cost',Comp.branchValue_cost,Comp.branchValue_val]
  change 5+(5+(1+((1+run.cost)+(1+(match folded.2 with
      | none=>Comp.pure none
      | some best=>Comp.bind (folded.1.storeDescriptorCache id high best)
        (fun installed=>Comp.pure (some installed))).cost))))≤62*width+43
  change run.cost≤62*width+2 at foldBound
  omega

end RegisterDyadicState
end SSSP.Primitives
