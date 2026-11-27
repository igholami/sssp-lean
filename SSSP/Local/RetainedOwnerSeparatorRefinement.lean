import SSSP.Local.RetainedOwnerParentSemantics
import SSSP.Local.OwnerDecompositionConstruction

/-! Simulation of the paper's postorder separator recurrence by physical
parent-scatter updates. The logical return map and child sums are proof-only;
the executed stage reads only retained cells and the retained parent order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem sum_updated_zero {α : Type} [DecidableEq α] (xs : List α) (nodup : xs.Nodup)
    (values : α→ℕ) (v : α) (zero : values v=0) (replacement : ℕ) :
    (xs.map (Function.update values v replacement)).sum=
      (xs.map values).sum+(if v∈xs then replacement else 0) :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
      have tail:=ih nodup.tail
      simp only [List.map_cons,List.sum_cons]
      rw [tail]
      by_cases same : a=v
      · subst a
        have absent : v∉xs:=(List.nodup_cons.mp nodup).1
        simp only [Function.update_self,zero,List.mem_cons_self,↓reduceIte,absent]
        omega
      · have reverse : v≠a:=Ne.symm same
        simp only [Function.update_of_ne same,List.mem_cons,reverse,false_or]
        omega

/-- The physical pending cell contains exactly one plus the residuals already
returned by the children. This is an erased simulation invariant. -/
def PendingInvariant (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (returned : Fin G.n→ℕ) : Prop :=
  ∀u,state.pendingValue u=1+(((rootedOfTree T root).children u).map returned).sum

 theorem step_pending_invariant (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (state : State input) (returned : Fin G.n→ℕ) (v : Fin G.n)
    (invariant : PendingInvariant input state returned) (unvisited : returned v=0) :
    PendingInvariant input (step input blockWord state v).val
      (Function.update returned v (if blockWord ≤ state.pendingValue v then 0 else state.pendingValue v)) :=by
  intro u
  rw [step_pending_value]
  rw [sum_updated_zero _ ((rootedOfTree T root).children_nodup u) returned v unvisited]
  simp only [(rootedOfTree T root).mem_children_iff]
  have pending:=invariant u
  omega

/-- Relate actual scalar cells to the established logical separator program.
The relation stores no additional runtime map. -/
def SeparatorRefines (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (logical : SeparatorState G.n) : Prop :=
  PendingInvariant input state logical.returned ∧∀u,state.markedValue u=logical.marked u

 theorem step_refines_separator (input : RetainedMSTSelectionInput G T root capacity live)
    (blockWord : ℕ) (state : State input) (logical : SeparatorState G.n) (v : Fin G.n)
    (refines : SeparatorRefines input state logical) (unvisited : logical.returned v=0) :
    SeparatorRefines input (step input blockWord state v).val
      (separatorStep (rootedOfTree T root).children blockWord v logical).val :=by
  rw [separatorStep_val]
  constructor
  · have h:=step_pending_invariant input blockWord state logical.returned v refines.1 unvisited
    simpa only [refines.1 v] using h
  · intro u
    rw [step_marked_value]
    by_cases same : v=u
    · subst u
      simp only [ite_true,Function.update_self]
      rw [refines.1 v]
    · simp only [same,↓reduceIte,Function.update_of_ne (Ne.symm same)]
      exact refines.2 u

end SSSP.Local.RetainedOwnerResidual
