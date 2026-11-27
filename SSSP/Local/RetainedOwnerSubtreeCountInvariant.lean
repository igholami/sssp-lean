import SSSP.Local.RetainedOwnerSubtreeCountStepSemantics
import SSSP.Local.OwnerMarkedSubtreeCount

/-! Erased accumulation invariant for the actual A₀ count sweep. -/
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

def CountInvariant (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (marks : Fin G.n→Bool) (returned : Fin G.n→ℕ) : Prop :=
  (∀u,state.markedValue u=marks u) ∧
    ∀u,state.pendingValue u=(if marks u then 1 else 0)+
      (((rootedOfTree T root).children u).map returned).sum

 theorem subtreeCountStep_invariant (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (marks : Fin G.n→Bool) (returned : Fin G.n→ℕ) (v : Fin G.n)
    (invariant : CountInvariant input state marks returned) (unvisited : returned v=0) :
    CountInvariant input (subtreeCountStep input state v).val marks
      (Function.update returned v (state.pendingValue v)) :=by
  constructor
  · intro u
    simpa only [State.markedValue,subtreeCountStep_marked] using invariant.1 u
  · intro u
    rw [subtreeCountStep_pending]
    rw [sum_updated_zero _ ((rootedOfTree T root).children_nodup u) returned v unvisited]
    simp only [(rootedOfTree T root).mem_children_iff]
    have pending:=invariant.2 u
    omega

 theorem count_word_bound (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) (marks : Fin G.n→Bool) (returned : Fin G.n→ℕ)
    (invariant : CountInvariant input state marks returned)
    (bound : ∀u,returned u≤markedSubtreeCount (rootedOfTree T root) marks u) (v : Fin G.n) :
    state.pendingValue v≤ input.graph.nWord :=by
  have sums : ∀xs : List (Fin G.n), (xs.map returned).sum≤
      (xs.map (markedSubtreeCount (rootedOfTree T root) marks)).sum :=by
    intro xs
    induction xs with
    | nil=>exact le_rfl
    | cons a xs ih=>
        have h:=bound a
        simp only [List.map_cons,List.sum_cons]
        omega
  have sumBound:=sums ((rootedOfTree T root).children v)
  have value:=invariant.2 v
  have countEq:=markedSubtreeCount_eq (rootedOfTree T root) marks v
  have countBound:=markedSubtreeCount_le (rootedOfTree T root) marks v
  rw [input.graph.nWord_eq]
  omega

end SSSP.Local.RetainedOwnerResidual
