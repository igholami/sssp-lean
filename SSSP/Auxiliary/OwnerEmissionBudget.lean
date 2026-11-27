import SSSP.Evaluation.LoggedCoverage
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def ownerEmissionBudget {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (weight : Fin D.N → ℝ) : ℝ :=
  ∑ x ∈ (Finset.univ.filter (fun x => st.emitted x = ⊤)), weight x

/-- A fresh log's weighted work is paid once by the still-unemitted-copy
budget. This uses the actual log's distinctness and final emitted labels. -/
theorem ownerEmissionLog_budget {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (before after : EvalState ONH hN) (events : EmissionLog D) (weight : Fin D.N → ℝ)
    (hw : ∀ x, 0 ≤ weight x) (ht : EmissionTraceInv after events)
    (hfresh : ∀ x d, (x,d) ∈ events → before.emitted x = ⊤)
    (hperm : ∀ x, before.emitted x ≠ ⊤ → after.emitted x ≠ ⊤) :
    (events.map (fun e => weight e.1)).sum + ownerEmissionBudget after weight ≤
      ownerEmissionBudget before weight := by
  let names := (events.map Prod.fst).toFinset
  let old := Finset.univ.filter (fun x => before.emitted x = ⊤)
  let new := Finset.univ.filter (fun x => after.emitted x = ⊤)
  have hnames : ∀ x, x ∈ names ↔ ∃ d, (x,d) ∈ events := by
    intro x
    simp only [names,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨a,d⟩,hm,he⟩
      dsimp only at he
      subst a
      exact ⟨d,hm⟩
    · rintro ⟨d,hm⟩
      exact ⟨(x,d),hm,rfl⟩
  have hdisj : Disjoint names new := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    obtain ⟨d,hd⟩ := (hnames x).mp hx
    have he := ht.consistent x d hd
    have hn' := (Finset.mem_filter.mp hn).2
    rw [he] at hn'
    cases hn'
  have hsub : names ∪ new ⊆ old := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨d,hd⟩ := (hnames x).mp hx
      exact hfresh x d hd
    · have hn := (Finset.mem_filter.mp hx).2
      by_contra ho
      exact hperm x ho hn
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
  rw [Finset.sum_union hdisj] at hs
  have hlog : (events.map (fun e => weight e.1)).sum = ∑ x ∈ names, weight x := by
    rw [List.sum_toFinset weight ht.distinct]
    simp only [List.map_map]
    rfl
  rw [hlog]
  exact hs
end SSSP.Auxiliary
