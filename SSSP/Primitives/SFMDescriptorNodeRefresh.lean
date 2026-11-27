import SSSP.Primitives.SFMNodeMinimumCorrectness

/-! One counted clipped refresh, separated so its physical cache mutation can
be certified before composing the retained descriptor loop. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] noncomputable def refreshDescriptorNode {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (clipLower clipUpper : ℕ) :
    Comp (Option {updated : RegisterDyadicState capacity slots k live //
      updated.arena.contents.table.written=state.arena.contents.table.written}) :=
  (Comp.invoke fun _=>state.layout.lower.read node).bindCertified fun lower hlower =>
  (Comp.invoke fun _=>state.layout.upper.read node).bindCertified fun upper hupper =>
    let skip : Comp (Option {updated : RegisterDyadicState capacity slots k live //
        updated.arena.contents.table.written=state.arena.contents.table.written}) :=
      Comp.pure (some ⟨state,rfl⟩)
    let work : Comp (Option {updated : RegisterDyadicState capacity slots k live //
        updated.arena.contents.table.written=state.arena.contents.table.written}) :=
      Comp.bind (Comp.wordLe clipLower lower.val) fun afterStart =>
      Comp.bind (Comp.branchValue afterStart) fun afterStart =>
        if afterStart then
          Comp.bind (Comp.wordLe upper.val clipUpper) fun beforeEnd =>
          Comp.bind (Comp.branchValue beforeEnd) fun beforeEnd =>
            if beforeEnd then
              (Comp.wordLt lower.val upper.val).bindCertified fun nonempty hnonempty =>
              (Comp.branchValue nonempty).bindCertified fun chosen hchosen =>
                if empty : chosen=true then
                  (Comp.wordAdd state.keys.finite.span.length 0).bindCertified fun size hsize =>
                  (Comp.wordLe upper.val size).bindCertified fun safe hsafe =>
                  (Comp.branchValue safe).bindCertified fun selected hselected =>
                    if inside : selected=true then by
                      have hl : lower=state.layout.lower.view node := hlower.trans (SFMHandleColumn.read_val _ _)
                      have hu : upper=state.layout.upper.view node := hupper.trans (SFMHandleColumn.read_val _ _)
                      have proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val := by
                        rw [←hl,←hu]
                        exact of_decide_eq_true ((hnonempty.symm.trans hchosen.symm).trans empty)
                      have inKeys : (state.layout.upper.view node).val≤slots := by
                        rw [←hu]
                        have upperSize : upper.val≤size := of_decide_eq_true ((hsafe.symm.trans hselected.symm).trans inside)
                        have size_eq : size=slots := by
                          rw [hsize,Comp.wordAdd_val,Nat.add_zero,state.keys.finite.span_length_eq]
                        omega
                      exact (Comp.invoke fun _=>state.refreshNode node proper inKeys).bindCertified fun updated hupdated =>
                        Comp.pure (some ⟨updated,by rw [hupdated,Comp.invoke_val];rfl⟩)
                    else Comp.pure none
                else Comp.pure none
            else skip
        else skip
    work

end RegisterDyadicState
end SSSP.Primitives
