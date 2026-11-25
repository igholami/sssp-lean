import SSSP.Evaluation.LoggedProjection
import SSSP.Evaluation.LeafFeasibility

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Log entries name distinct already-emitted leaves; emitted leaves never have
unopened lifecycle status. This invariant permits consuming an emission log
incrementally without rescanning local tentative/emitted arrays. -/
structure EmissionTraceInv {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (events : EmissionLog D) : Prop where
  marked : ∀ x, st.emitted x ≠ ⊤ → st.status (ONH.leaf x) ≠ .unopened
  consistent : ∀ x d, (x, d) ∈ events → st.emitted x = (d : WithTop ℝ)
  distinct : (events.map Prod.fst).Nodup

set_option maxHeartbeats 3000000 in
theorem splitRunAt_emitted_status_eq {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (X : Fin ONH.K) (b z : ℝ) (lo hi : ℕ) (x : Fin D.N)
    (st : EvalState ONH hN) :
    (splitRunAt aux X b z lo hi x st).val.2.emitted = st.emitted ∧
    (splitRunAt aux X b z lo hi x st).val.2.status = st.status := by
  unfold splitRunAt
  dsimp only
  by_cases hdep : ONH.forest.depth X + 1 ≤ ONH.forest.depth (ONH.leaf x)
  · simp only [hdep, ↓reduceDIte, Comp.bind_val', Comp.emit_val]
    generalize hc : (queryLA aux.hIdx.laIdx (ONH.leaf x) (ONH.forest.depth X + 1) hdep).val = ci
    by_cases hL : lo < aux.childIdx ci <;>
      by_cases hR : aux.childIdx ci < hi <;>
      cases hcl : aux.childArr X (aux.childIdx ci - 1) <;>
      cases hcr : aux.childArr X (aux.childIdx ci + 1) <;>
      simp_all only [hL, hR, hcl, hcr, ↓reduceIte, Comp.bind_val', Comp.emit_val, Comp.pure_val,
        Comp.realAdd_val, Comp.realMax_val, decreaseLeaf_emitted_eq, decreaseLeaf_status_eq,
        and_self]
  · simp only [hdep, ↓reduceDIte, Comp.pure_val, and_self]

theorem emissionTraceInv_status_write {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (events : EmissionLog D) (hi : EmissionTraceInv st events)
    (X : Fin ONH.K) (newStatus : EvalNodeStatus ONH.K) (hne : newStatus ≠ .unopened) :
    EmissionTraceInv {st with status := Function.update st.status X newStatus} events := by
  refine ⟨?_, hi.consistent, hi.distinct⟩
  intro x hx
  by_cases heq : ONH.leaf x = X
  · simpa only [heq, Function.update_self] using hne
  · simpa only [Function.update_of_ne heq] using hi.marked x hx

theorem emissionTraceInv_same_metadata {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st st' : EvalState ONH hN) (events : EmissionLog D)
    (hem : st'.emitted = st.emitted) (hs : st'.status = st.status)
    (hi : EmissionTraceInv st events) : EmissionTraceInv st' events := by
  refine ⟨?_, ?_, hi.distinct⟩
  · intro x hx; rw [hem] at hx; rw [hs]; exact hi.marked x hx
  · intro x d hx; rw [hem]; exact hi.consistent x d hx

/-- The leaf branch's new event is fresh, its value matches the stored emission,
and it permanently marks that leaf as no longer unopened. -/
theorem emissionTraceInv_emit {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (events : EmissionLog D) (hi : EmissionTraceInv st events)
    (x : Fin D.N) (d : ℝ) (hs : st.status (ONH.leaf x) = .unopened) :
    EmissionTraceInv
      { st with
        emitted := Function.update st.emitted x (d : WithTop ℝ)
        status := Function.update st.status (ONH.leaf x) .retired }
      ((x, d) :: events) := by
  have htop : st.emitted x = ⊤ := by
    by_contra hne
    exact hi.marked x hne hs
  have hnot : x ∉ events.map Prod.fst := by
    intro hm
    obtain ⟨⟨z, a⟩, hza, heq⟩ := List.mem_map.mp hm
    dsimp only at heq
    subst z
    have hv := hi.consistent x a hza
    rw [htop] at hv
    cases hv
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    change Function.update st.status (ONH.leaf x) .retired (ONH.leaf y) ≠ .unopened
    change Function.update st.emitted x (d : WithTop ℝ) y ≠ ⊤ at hy
    by_cases hxy : y = x
    · subst y
      rw [Function.update_self]
      intro h; cases h
    · have hyold : st.emitted y ≠ ⊤ := by
        simpa only [Function.update_of_ne hxy] using hy
      have hleafne : ONH.leaf y ≠ ONH.leaf x := fun heq => hxy (ONH.leaf_inj heq)
      rw [Function.update_of_ne hleafne]
      exact hi.marked y hyold
  · intro y a hya
    change Function.update st.emitted x (d : WithTop ℝ) y = (a : WithTop ℝ)
    rcases List.mem_cons.mp hya with heq | hold
    · cases heq
      exact Function.update_self _ _ _
    · have hxy : y ≠ x := by
        intro heq
        subst y
        have hv := hi.consistent x a hold
        rw [htop] at hv
        cases hv
      rw [Function.update_of_ne hxy]
      exact hi.consistent y a hold
  · simpa only [List.map_cons] using List.nodup_cons.mpr ⟨hnot, hi.distinct⟩

end SSSP.Evaluation
