import SSSP.Primitives.SFMDescriptorRefreshMemberPreservation
import SSSP.Primitives.SFMDescriptorMemberOrigin

/-! The clipped refresh writes member handles only inside its clipping
interval. In particular the completed earlier packed prefix is untouched. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

theorem refreshDescriptorNode_member_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ) (i : Fin slots) (earlier : i.val<clipLower)
    (updated : {out : RegisterDyadicState capacity slots k live //
      out.arena.contents.table.written=state.arena.contents.table.written})
    (run : (state.refreshDescriptorNode node clipLower clipUpper).val=some updated) :
    (updated.val.nodeOf.view i).val=(state.nodeOf.view i).val := by
  unfold refreshDescriptorNode at run
  repeat' first
    | simp only [Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
        Comp.branchValue_val,Comp.wordAdd_val,Nat.add_zero,RetainedScalarArray.span_length_eq,
        SFMHandleColumn.read_val,Comp.pure_val] at run
    | split_ifs at run
  all_goals cases run
  all_goals first
    | rfl
    | rw [refreshNode_member]
      have lower : clipLower≤ (state.layout.lower.view node).val := of_decide_eq_true (by assumption)
      have outside : ¬((state.layout.lower.view node).val≤ i.val ∧
          i.val<(state.layout.upper.view node).val) := by omega
      rw [if_neg outside]

theorem refreshDescriptorNodes_member_before {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤ state.arena.contents.table.written)
    (i : Fin slots) (earlier : i.val<clipLower)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.refreshDescriptorNodes clipLower clipUpper cursor remaining bounded).val=some updated) :
    (updated.nodeOf.view i).val=(state.nodeOf.view i).val := by
  rw [refreshDescriptorNodes] at run
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val] at run
  split_ifs at run with stop
  · have same : state=updated:=Option.some.inj run
    subst updated
    rfl
  · have positive : 0<remaining := by
      have nonzero : remaining≠0 := by intro zero;exact stop (decide_eq_true zero)
      omega
    have readable : cursor<state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity:=⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node:=(state.arena.contents.read index readable).val
    simp only [Comp.bind_val',Comp.invoke_val] at run
    split at run
    · simp only [Comp.pure_val,reduceCtorEq] at run
    · rename_i next equation
      have first : (state.refreshDescriptorNode node clipLower clipUpper).val=some next := by
        simpa only [Comp.branchValue_val] using equation
      have preserved:=state.refreshDescriptorNode_member_before node clipLower clipUpper i earlier next first
      simp only [Comp.bindCertified_val,Comp.wordAdd_val,Comp.wordSub_val,Comp.invoke_val] at run
      exact (refreshDescriptorNodes_member_before next.val clipLower clipUpper (cursor+1) (remaining-1) _ i earlier updated run).trans preserved
termination_by remaining
decreasing_by omega

end RegisterDyadicState
end SSSP.Primitives
