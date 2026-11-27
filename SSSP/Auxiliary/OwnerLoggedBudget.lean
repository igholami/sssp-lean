import SSSP.Auxiliary.OwnerEmissionBudget
import SSSP.Evaluation.SlotInvariants
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem visitNodeLogged_emitted_nontop {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
    (st : EvalState ONH hN) :
    ∀ x, st.emitted x ≠ ⊤ → (visitNodeLogged aux fuel X u v cap p (st, [])).val.1.emitted x ≠ ⊤ := by
  let P : LoggedState ONH hN → Prop := fun s => ∀ x, st.emitted x ≠ ⊤ → s.1.emitted x ≠ ⊤
  have hsp : ∀ X b z lo hi x s events, P (s,events) → P ((splitRunAt aux X b z lo hi x s).val.2,events) := by
    intro Y b z lo hi x s events hp y hy
    rw [(splitRunAt_emitted_status_eq aux Y b z lo hi x s).1]
    exact hp y hy
  have hwr : ∀ X status s events, status ≠ .unopened → P (s,events) →
      P ({s with status := Function.update s.status X status},events) := by
    intro Y status s events hne hp
    exact hp
  have hem : ∀ x (d : ℝ) s events, s.status (ONH.leaf x) = .unopened → P (s,events) →
      P ({s with emitted := Function.update s.emitted x (d : WithTop ℝ)
                 status := Function.update s.status (ONH.leaf x) .retired},(x,d)::events) := by
    intro x d s events hs hp y hy
    change Function.update s.emitted x (d : WithTop ℝ) y ≠ ⊤
    by_cases he : y = x
    · subst y
      rw [Function.update_self]
      exact WithTop.coe_ne_top
    · rw [Function.update_of_ne he]
      exact hp y hy
  have hrel : ∀ d es s events, P (s,events) → P ((relaxOutAdj d es s).val,events) := by
    intro d es s events hp x hx
    rw [relaxOutAdj_emitted_eq]
    exact hp x hx
  exact visitNodeLogged_generic_invariant aux P hsp hwr hem hrel fuel X u v cap p st [] (fun _ h => h)

/-- Every actual logged cell pays its own external adjacency work from a
finite budget allocated once per local copy. No duplicate-emission assumption
is supplied by the scheduler: it follows from the logged evaluator. -/
theorem visitNodeLogged_weighted_budget {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
    (st : EvalState ONH hN) (cuts : Finset ℕ)
    (hs : StructInv ONH cuts st (fun _ => False)) (weight : Fin D.N → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    let call := visitNodeLogged aux fuel X u v cap p (st, [])
    (call.val.2.map (fun e => weight e.1)).sum + ownerEmissionBudget call.val.1 weight ≤
      ownerEmissionBudget st weight := by
  have hmarked : ∀ x, st.emitted x ≠ ⊤ → st.status (ONH.leaf x) ≠ .unopened := by
    intro x hx
    rw [(hs.emit_iff_leaf_ret x).mp hx]
    intro h
    cases h
  have hinit : EmissionTraceInv st ([] : EmissionLog D) := by
    refine ⟨hmarked,?_,List.nodup_nil⟩
    intro x d h
    cases h
  have ht := visitNodeLogged_traceInv aux fuel X u v cap p st [] hinit
  have hf := visitNodeLogged_events_fresh aux fuel X u v cap p st hmarked
  have hp := visitNodeLogged_emitted_nontop aux fuel X u v cap p st
  exact ownerEmissionLog_budget st _ _ weight hw ht hf hp
end SSSP.Auxiliary
