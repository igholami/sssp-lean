import SSSP.Local.RetainedOwnerResidualStep

/-! Count the actual raw-mark column before deciding whether the paper's
empty-mark fallback is needed. No set cardinality is evaluated at runtime. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def incrementMarked (marked : Bool) (count : ℕ) : Comp ℕ :=
  Comp.bind (Comp.branchValue marked) fun chosen =>
    if chosen then Comp.emit .wordAdd (count+1) else Comp.emit .wordAdd (count+0)

@[simp] theorem incrementMarked_val (marked : Bool) (count : ℕ) :
    (incrementMarked marked count).val=count+(if marked then 1 else 0) :=by
  cases marked <;> rfl
@[simp] theorem incrementMarked_cost (marked : Bool) (count : ℕ) :
    (incrementMarked marked count).cost=2 :=by
  cases marked <;> rfl

noncomputable def countMarked (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (remaining count : ℕ) (bound : remaining ≤ input.graph.nWord) : Comp ℕ :=
  Comp.bind (Comp.wordZeroGuard remaining) fun guard =>
    if stopped : guard.val=true then Comp.emit .wordAdd (count+0) else
      have positive : 0<remaining :=by
        apply Nat.pos_of_ne_zero
        intro zero
        apply stopped
        rw [guard.property,zero]
        rfl
      (Comp.emit .wordSub (remaining-1)).bindCertified fun previous previous_eq =>
        have before : previous < G.n :=by
          have size:=input.graph.nWord_eq
          simp only [Comp.emit_val] at previous_eq
          omega
        have nextBound : previous ≤ input.graph.nWord :=by
          simp only [Comp.emit_val] at previous_eq
          omega
        Comp.bind (readRetainedScalar state.marked state.marked_owned ⟨previous,before⟩) fun marked =>
        Comp.bind (incrementMarked marked count) fun next =>
          Comp.invoke fun _=>countMarked input state previous next nextBound
termination_by remaining
decreasing_by
  simp only [Comp.emit_val] at previous_eq
  omega

set_option backward.isDefEq.respectTransparency false in
 theorem countMarked_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) : ∀remaining count (bound : remaining ≤ input.graph.nWord),
      (countMarked input state remaining count bound).cost ≤ 10*remaining+3 :=by
  intro remaining
  induction remaining with
  | zero=>
      intro count bound
      rw [countMarked]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        decide_true,↓reduceDIte,Comp.emit_cost]
      omega
  | succ remaining ih=>
      intro count bound
      rw [countMarked]
      simp only [Comp.bind_cost',Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,
        Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte]
      simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Nat.add_sub_cancel,
        Comp.bind_cost',readRetainedScalar_cost,incrementMarked_cost,Comp.invoke_cost]
      have tailBound:=ih (incrementMarked
        (readRetainedScalar state.marked state.marked_owned
          ⟨remaining,by have:=input.graph.nWord_eq;omega⟩).val count).val (by omega)
      omega

end SSSP.Local.RetainedOwnerResidual
