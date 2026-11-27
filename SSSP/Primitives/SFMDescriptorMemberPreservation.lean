import SSSP.Primitives.SFMDescriptorRefresh
import SSSP.Primitives.SFMDescriptorNodeMemberInvariant

/-! The full executed descriptor loop preserves previously valid minima. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNodes_preserves_member {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤state.arena.contents.table.written)
    (i : Fin slots) (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated)
    (correct : NodeMemberCorrect state i) :
    NodeMemberCorrect updated i := by
  rw [refreshDescriptorNodes] at run
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val] at run
  split_ifs at run with stop
  · have he : state=updated := Option.some.inj run
    subst updated
    exact correct
  · have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    have readable : cursor<state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    simp only [Comp.bind_val',Comp.invoke_val] at run
    split at run
    · simp only [Comp.pure_val,reduceCtorEq] at run
    · rename_i next equation
      have stepRun : (state.refreshDescriptorNode node clipLower clipUpper).val=some next := by
        simpa only [Comp.branchValue_val] using equation
      have first := state.refreshDescriptorNode_preserves_member node clipLower clipUpper i next stepRun correct
      simp only [Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val,Comp.invoke_val] at run
      exact refreshDescriptorNodes_preserves_member next.val clipLower clipUpper (cursor+1) (remaining-1) _ i updated run first
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
