import SSSP.Local.RetainedOwnerBoundaryStep

/-! Scan actual parent edges and store boundary pivots in the computed
nonpivot component's two scalar slots. Adjacent pivots need no component slot. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def boundaryEdgeStep (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (child : Fin G.n) : Comp (BoundaryState input) :=
  Comp.bind (readOwnerParent input child) fun parent=>
  Comp.bind (Comp.branchValue parent) fun decoded=>
    match decoded with
    | none=>Comp.pure state
    | some p=>
      Comp.bind (readRetainedScalar state.components.source.marked state.components.source.marked_owned child) fun childMarked=>
      Comp.bind (readRetainedScalar state.components.source.marked state.components.source.marked_owned p) fun parentMarked=>
      Comp.bind (Comp.branchValue childMarked) fun childPivot=>
        if childPivot then
          Comp.bind (Comp.branchValue parentMarked) fun parentPivot=>
            if parentPivot then Comp.pure state else
              Comp.bind (readRetainedScalar state.components.labels state.components.labels_owned p) fun component=>
                recordBoundary input state component child child
        else
          Comp.bind (Comp.branchValue parentMarked) fun parentPivot=>
            if parentPivot then
              Comp.bind (readRetainedScalar state.components.labels state.components.labels_owned child) fun component=>
                recordBoundary input state component p child
            else Comp.pure state

 theorem boundaryEdgeStep_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (child : Fin G.n) : (boundaryEdgeStep input state child).cost≤40 :=by
  have parentCost:=readOwnerParent_cost input child
  have recordCost:=recordBoundary_cost input state
  unfold boundaryEdgeStep
  simp only [Comp.bind_cost',Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost];omega
  · rename_i decoded p parentEq
    simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
    split
    · simp only [Comp.bind_cost',Comp.branchValue_cost]
      split
      · simp only [Comp.pure_cost];omega
      · simp only [Comp.bind_cost',readRetainedScalar_cost]
        have bound:=recordCost (readRetainedScalar state.components.labels state.components.labels_owned p).val child child
        omega
    · simp only [Comp.bind_cost',Comp.branchValue_cost]
      split
      · simp only [Comp.bind_cost',readRetainedScalar_cost]
        have bound:=recordCost (readRetainedScalar state.components.labels state.components.labels_owned child).val p child
        omega
      · simp only [Comp.pure_cost];omega

noncomputable def scanBoundaries (input : RetainedMSTSelectionInput G T root capacity live)
    (remaining : ℕ) (bound : remaining≤ input.graph.nWord) (state : BoundaryState input) : Comp (BoundaryState input) :=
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
        Comp.bind (Comp.invoke fun _=>boundaryEdgeStep input state ⟨previous,indexBound⟩) fun next=>
          Comp.invoke fun _=>scanBoundaries input previous nextBound next
termination_by remaining
decreasing_by rw [previous_eq,Comp.wordSub_val];omega

 theorem scanBoundaries_cost (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀remaining (bound : remaining≤ input.graph.nWord) (state : BoundaryState input),
    (scanBoundaries input remaining bound state).cost≤45*remaining+2 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro bound state
      rw [scanBoundaries]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,decide_true,
        ↓reduceDIte,Comp.pure_cost]
      omega
  | succ remaining ih=>
      intro bound state
      have indexBound : remaining<G.n :=by have:=input.graph.nWord_eq;omega
      let child : Fin G.n:=⟨remaining,indexBound⟩
      have step:=boundaryEdgeStep_cost input state child
      have tail:=ih (by omega) (boundaryEdgeStep input state child).val
      rw [scanBoundaries]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_one_ne_zero,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_cost,Comp.wordSub_cost,
        Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_cost,Comp.invoke_val]
      change 2+(1+((1+(boundaryEdgeStep input state child).cost)+
        (1+(scanBoundaries input remaining (by omega) (boundaryEdgeStep input state child).val).cost)))≤_
      omega

end SSSP.Local.RetainedOwnerResidual
