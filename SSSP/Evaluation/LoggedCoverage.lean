import SSSP.Evaluation.LoggedInvariant

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

def EventCoverage {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (baseline st : EvalState ONH hN) (events : EmissionLog D) : Prop :=
  ∀ x, baseline.emitted x = ⊤ → st.emitted x ≠ ⊤ → ∃ d, (x, d) ∈ events

theorem visitNodeLogged_new_emissions_logged {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
    (st : EvalState ONH hN) :
    EventCoverage st (visitNodeLogged aux fuel X u v cap p (st, [])).val.1
      (visitNodeLogged aux fuel X u v cap p (st, [])).val.2 := by
  let P : LoggedState ONH hN → Prop := fun s => EventCoverage st s.1 s.2
  have hsp : ∀ X b z lo hi x s events, P (s, events) →
      P ((splitRunAt aux X b z lo hi x s).val.2, events) := by
    intro Y b z lo hi x s events hp
    intro a ha hb
    exact hp a ha (by rw [(splitRunAt_emitted_status_eq aux Y b z lo hi x s).1] at hb; exact hb)
  have hwr : ∀ X newStatus s events, newStatus ≠ .unopened → P (s, events) →
      P ({s with status := Function.update s.status X newStatus}, events) := by
    intro Y newStatus s events hne hp
    exact hp
  have hem : ∀ x (d : ℝ) s events, s.status (ONH.leaf x) = .unopened → P (s, events) →
      P ({ s with
        emitted := Function.update s.emitted x (d : WithTop ℝ)
        status := Function.update s.status (ONH.leaf x) .retired }, (x,d) :: events) := by
    intro x d s events hs hp
    intro y hy hnew
    by_cases heq : y = x
    · subst y; exact ⟨d, List.mem_cons_self ..⟩
    · have hold : s.emitted y ≠ ⊤ := by simpa only [Function.update_of_ne heq] using hnew
      obtain ⟨a, ha⟩ := hp y hy hold
      exact ⟨a, List.mem_cons_of_mem _ ha⟩
  have hrel : ∀ d es s events, P (s, events) → P ((relaxOutAdj d es s).val, events) := by
    intro d es s events hp y hy hn
    rw [relaxOutAdj_emitted_eq] at hn
    exact hp y hy hn
  apply visitNodeLogged_generic_invariant aux P hsp hwr hem hrel fuel X u v cap p st []
  intro y hy hn
  exact False.elim (hn hy)

/-- Every newly logged event belongs to a leaf that was still un-emitted on
entry to this cell visit, even when prior cells have already emitted others. -/
theorem visitNodeLogged_events_fresh {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (p : Option ℝ)
    (st : EvalState ONH hN)
    (hmarked : ∀ x, st.emitted x ≠ ⊤ → st.status (ONH.leaf x) ≠ .unopened) :
    ∀ x d, (x, d) ∈ (visitNodeLogged aux fuel X u v cap p (st, [])).val.2 →
      st.emitted x = ⊤ := by
  let P : LoggedState ONH hN → Prop := fun s =>
    (∀ x, st.emitted x ≠ ⊤ → s.1.status (ONH.leaf x) ≠ .unopened) ∧
    (∀ x d, (x,d) ∈ s.2 → st.emitted x = ⊤)
  have hsp : ∀ X b z lo hi x s events, P (s, events) →
      P ((splitRunAt aux X b z lo hi x s).val.2, events) := by
    intro Y b z lo hi x s events hp
    refine ⟨?_, hp.2⟩
    intro a ha
    rw [(splitRunAt_emitted_status_eq aux Y b z lo hi x s).2]
    exact hp.1 a ha
  have hwr : ∀ X newStatus s events, newStatus ≠ .unopened → P (s, events) →
      P ({s with status := Function.update s.status X newStatus}, events) := by
    intro Y status s events hne hp
    refine ⟨?_, hp.2⟩
    intro a ha
    change Function.update s.status Y status (ONH.leaf a) ≠ .unopened
    by_cases heq : ONH.leaf a = Y
    · rw [heq, Function.update_self]; exact hne
    · rw [Function.update_of_ne heq]; exact hp.1 a ha
  have hem : ∀ x (d : ℝ) s events, s.status (ONH.leaf x) = .unopened → P (s, events) →
      P ({ s with
        emitted := Function.update s.emitted x (d : WithTop ℝ)
        status := Function.update s.status (ONH.leaf x) .retired }, (x,d) :: events) := by
    intro x d s events hs hp
    have hold : st.emitted x = ⊤ := by
      by_contra hne
      exact hp.1 x hne hs
    refine ⟨?_, ?_⟩
    · intro a ha
      change Function.update s.status (ONH.leaf x) .retired (ONH.leaf a) ≠ .unopened
      by_cases heq : ONH.leaf a = ONH.leaf x
      · rw [heq, Function.update_self]; intro h; cases h
      · rw [Function.update_of_ne heq]; exact hp.1 a ha
    · intro a t hat
      rcases List.mem_cons.mp hat with heq | hmem
      · cases heq; exact hold
      · exact hp.2 a t hmem
  have hrel : ∀ d es s events, P (s, events) → P ((relaxOutAdj d es s).val, events) := by
    intro d es s events hp
    refine ⟨?_, hp.2⟩
    intro a ha
    rw [relaxOutAdj_status_eq]
    exact hp.1 a ha
  exact (visitNodeLogged_generic_invariant aux P hsp hwr hem hrel fuel X u v cap p st []
    ⟨hmarked, by intro a t ht; cases ht⟩).2

end SSSP.Evaluation
