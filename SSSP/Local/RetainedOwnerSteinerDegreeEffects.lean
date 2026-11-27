import SSSP.Local.RetainedOwnerSteinerDegreeStepSemantics

/-! Exact cell effects of the tested active-parent-edge update. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

def ActiveParent (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (totalMarks : ℕ) (v : Fin G.n) : Prop :=
  (∃p,(rootedOfTree T root).parent v=some p) ∧0<state.pendingValue v ∧state.pendingValue v<totalMarks

 theorem steinerDegreeStep_value (input : RetainedMSTSelectionInput G T root capacity live)
    (totalMarks : ℕ) (state : DegreeState input) (v u : Fin G.n) :
    (steinerDegreeStep input totalMarks state v).val.degreeValue u=state.degreeValue u+
      (if ActiveParent input state.values totalMarks v then
        (if v=u then 1 else 0)+(if (rootedOfTree T root).parent v=some u then 1 else 0) else 0) :=by
  classical
  cases parentEq : (rootedOfTree T root).parent v with
  | none=>
      have inactive : ¬ActiveParent input state.values totalMarks v :=by
        rintro ⟨⟨p,hp⟩,rest⟩
        rw [parentEq] at hp
        cases hp
      unfold steinerDegreeStep
      simp only [Comp.bindCertified_val,input.readParentCode_spec v,parentEq,Comp.bind_val',
        Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,inactive,↓reduceIte,Nat.add_zero]
  | some p=>
      unfold steinerDegreeStep
      simp only [Comp.bindCertified_val,input.readParentCode_spec v,parentEq,Comp.bind_val',
        Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
        readRetainedScalar_val]
      by_cases zero : state.values.pendingValue v=0
      · have inactive : ¬ActiveParent input state.values totalMarks v :=by
          intro h
          have positive:=h.2.1
          omega
        simp only [zero,decide_true,↓reduceIte,Comp.pure_val,inactive,Nat.add_zero]
      · have positive : 0<state.values.pendingValue v:=Nat.pos_of_ne_zero zero
        simp only [zero,decide_false,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val,
          Comp.branchValue_val]
        by_cases proper : state.values.pendingValue v<totalMarks
        · have active : ActiveParent input state.values totalMarks v:=⟨⟨p,parentEq⟩,positive,proper⟩
          simp only [proper,decide_true,↓reduceIte,Comp.bind_val',active]
          rw [incrementParentDegree_value,DegreeState.increment_value]
          simp only [parentEq]
          omega
        · have inactive : ¬ActiveParent input state.values totalMarks v:=by
            intro h
            exact proper h.2.2
          simp only [proper,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val,inactive,Nat.add_zero]

end SSSP.Local.RetainedOwnerResidual
