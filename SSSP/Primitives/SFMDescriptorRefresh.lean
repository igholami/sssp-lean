import SSSP.Primitives.SFMDescriptorNodeRefresh
import SSSP.Primitives.SFMNodePrefixOperations

/-! Consume retained descriptor IDs, refreshing only nodes in the supplied
newly exposed subtree. Split callers pass the old straddling-node interval;
unchanged cached nodes are skipped. Initialization passes the whole key range.
All clipping/range tests and Option dispatches are actual counted controls.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

noncomputable def refreshDescriptorNodes {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (clipLower clipUpper cursor remaining : ℕ)
    (bounded : cursor+remaining≤state.arena.contents.table.written) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  (Comp.wordZeroGuard remaining).bindCertified fun guard hguard =>
    if stop : guard.val=true then Comp.pure (some state) else
      have positive : 0<remaining := by
        have hn : remaining≠0 := by
          intro hz
          exact stop (by rw [hguard];simp only [Comp.wordZeroGuard_val,hz,decide_true])
        omega
      have readable : cursor<state.arena.contents.table.written := by omega
      let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
      Comp.bind (Comp.invoke fun _=>state.arena.contents.read index readable) fun node =>
      Comp.bind (state.refreshDescriptorNode node clipLower clipUpper) fun result=>
        Comp.bind (Comp.branchValue result) fun selected=>
          match selected with
          | none => Comp.pure none
          | some updated =>
            (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
            (Comp.wordSub remaining 1).bindCertified fun left hleft =>
              Comp.invoke fun _=>refreshDescriptorNodes updated.val clipLower clipUpper next left (by
                rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val,updated.property]
                omega)
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

end RegisterDyadicState
end SSSP.Primitives
