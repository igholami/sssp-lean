import SSSP.Local.RetainedOwnerCorridorEmitStep
import SSSP.Local.RetainedOwnerCorridorCutScan
import SSSP.Local.RetainedOwnerCorridorFiberCharge

/-! Actual descending scan of all corridor rows, retaining their cut bits.
The path-work sum is an erased mathematical analysis of the executed rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity reserved : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def scanBufferedCorridors (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining : ℕ) (bound : remaining≤ input.graph.nWord) (state : BufferedOwnerCutState input reserved)
    (room : state.columns.source.written+2*remaining≤reserved) :
    Comp (BufferedOwnerCutState input reserved) :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard=>
    if stopped : guard.val=true then Comp.pure state else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      (Comp.wordSub remaining 1).bindCertified fun previous previous_eq=>
        have indexBound : previous<G.n :=by
          rw [previous_eq,Comp.wordSub_val]
          have:=input.graph.nWord_eq
          omega
        have nextBound : previous≤ input.graph.nWord :=by rw [previous_eq,Comp.wordSub_val];omega
        (Comp.invoke fun _=>emitOwnerCorridorRow input state ⟨previous,indexBound⟩ (by omega)).bindCertified fun next next_eq=>
          have nextRoom : next.columns.source.written+2*previous≤reserved :=by
            rw [next_eq,Comp.invoke_val]
            have written:=emitOwnerCorridorRow_written input state ⟨previous,indexBound⟩ (by omega)
            have previousValue : previous=remaining-1 :=by
              simpa only [Comp.wordSub_val] using previous_eq
            omega
          Comp.invoke fun _=>scanBufferedCorridors input previous nextBound next nextRoom
termination_by remaining
decreasing_by rw [previous_eq,Comp.wordSub_val];omega

 theorem scanBufferedCorridors_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BufferedOwnerCutState input reserved)
      (room : state.columns.source.written+2*remaining≤reserved),
    (scanBufferedCorridors input remaining bound state room).cost≤
      185*remaining+44*corridorRowWork input state.cuts remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state room
      rw [scanBufferedCorridors]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,
        ↓reduceDIte,Comp.pure_cost,corridorRowWork,Finset.range_zero,Finset.sum_empty]
      omega
  | succ remaining ih=>
      intro bound state room
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have rowRoom : state.columns.source.written+2≤reserved:=by omega
      let next:=(emitOwnerCorridorRow input state child rowRoom).val
      have written:=emitOwnerCorridorRow_written input state child rowRoom
      have nextRoom : next.columns.source.written+2*remaining≤reserved:=by dsimp only [next];omega
      have step:=emitOwnerCorridorRow_cost input state child rowRoom
      have tail:=ih (by omega) next nextRoom
      have workNext : corridorRowWork input next.cuts remaining=corridorRowWork input state.cuts remaining:=rfl
      rw [workNext] at tail
      have work : corridorRowWork input state.cuts (remaining+1)=corridorRowWork input state.cuts remaining+
          componentCorridorEdges input state.cuts.boundaries state.cuts.boundaryBounds state.cuts.boundaryPairs child :=by
        simp only [corridorRowWork,Finset.sum_range_succ,indexBound,↓reduceDIte]
        rfl
      rw [scanBufferedCorridors]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_one_ne_zero,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,Comp.wordSub_cost,
        Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(emitOwnerCorridorRow input state child rowRoom).cost)+
        (1+(scanBufferedCorridors input remaining (by omega) next nextRoom).cost)))≤_
      rw [work]
      omega

 theorem scanBufferedCorridors_cost_linear (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BufferedOwnerCutState input reserved)
    (room : state.columns.source.written+2*input.graph.nWord≤reserved)
    (anchors : ∀v,state.cuts.boundaries.components.labelValue v=deletedComponentAnchor (rootedOfTree T root)
      state.cuts.boundaries.components.source.markedValue v) :
    (scanBufferedCorridors input input.graph.nWord (le_refl _) state room).cost≤229*input.graph.nWord+2 :=by
  have cost:=scanBufferedCorridors_cost input input.graph.nWord (le_refl _) state room
  rw [corridorRowWork_full] at cost
  have work:=sum_componentCorridorEdges_le input state.cuts.boundaries state.cuts.boundaryBounds state.cuts.boundaryPairs anchors
  have nodes:=input.graph.nWord_eq
  omega

end SSSP.Local.RetainedOwnerResidual
