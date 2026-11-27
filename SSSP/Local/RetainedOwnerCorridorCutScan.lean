import SSSP.Local.RetainedOwnerCorridorRowStep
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
  {capacity : ℕ} {live : List (ScalarSpan capacity)}

noncomputable def corridorRowWork (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (remaining : ℕ) : ℕ :=
  ∑v∈Finset.range remaining,if h : v<G.n then componentCorridorEdges input state.boundaries
    state.boundaryBounds state.boundaryPairs ⟨v,h⟩ else 0

noncomputable def scanCorridorCuts (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining : ℕ) (bound : remaining≤ input.graph.nWord) (state : OwnerCutState input) :
    Comp (OwnerCutState input) :=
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
        Comp.bind (Comp.invoke fun _=>ownerCorridorRowStep input state ⟨previous,indexBound⟩) fun next=>
          Comp.invoke fun _=>scanCorridorCuts input previous nextBound next.state
termination_by remaining
decreasing_by rw [previous_eq,Comp.wordSub_val];omega

 theorem corridorRowWork_step (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) (row : Fin G.n) (remaining : ℕ) :
    corridorRowWork input (ownerCorridorRowStep input state row).val.state remaining=
      corridorRowWork input state remaining :=rfl

 theorem scanCorridorCuts_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : OwnerCutState input),
    (scanCorridorCuts input remaining bound state).cost≤
      134*remaining+44*corridorRowWork input state remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [scanCorridorCuts]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,
        ↓reduceDIte,Comp.pure_cost,corridorRowWork,Finset.range_zero,Finset.sum_empty]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have step:=ownerCorridorRowStep_cost input state child
      have tail:=ih (by omega) (ownerCorridorRowStep input state child).val.state
      rw [corridorRowWork_step] at tail
      have work : corridorRowWork input state (remaining+1)=corridorRowWork input state remaining+
          componentCorridorEdges input state.boundaries state.boundaryBounds state.boundaryPairs child :=by
        simp only [corridorRowWork,Finset.sum_range_succ,indexBound,↓reduceDIte]
        rfl
      rw [scanCorridorCuts]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_one_ne_zero,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,Comp.wordSub_cost,
        Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(ownerCorridorRowStep input state child).cost)+
        (1+(scanCorridorCuts input remaining (by omega) (ownerCorridorRowStep input state child).val.state).cost)))≤_
      rw [work]
      omega

 theorem corridorRowWork_full (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input) :
    corridorRowWork input state input.graph.nWord=
      ∑row : Fin G.n,componentCorridorEdges input state.boundaries state.boundaryBounds state.boundaryPairs row :=by
  rw [input.graph.nWord_eq]
  unfold corridorRowWork
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [Fin.isLt,↓reduceDIte]

 theorem scanCorridorCuts_cost_linear (input : RetainedMSTSelectionInput G T root capacity live)
    (state : OwnerCutState input)
    (anchors : ∀v,state.boundaries.components.labelValue v=deletedComponentAnchor (rootedOfTree T root)
      state.boundaries.components.source.markedValue v) :
    (scanCorridorCuts input input.graph.nWord (le_refl _) state).cost≤178*input.graph.nWord+2 :=by
  have cost:=scanCorridorCuts_cost input input.graph.nWord (le_refl _) state
  rw [corridorRowWork_full] at cost
  have work:=sum_componentCorridorEdges_le input state.boundaries state.boundaryBounds state.boundaryPairs anchors
  have nodes:=input.graph.nWord_eq
  omega

end SSSP.Local.RetainedOwnerResidual
