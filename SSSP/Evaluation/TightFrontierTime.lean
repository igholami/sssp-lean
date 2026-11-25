import SSSP.Evaluation.ProtectedAvailability

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem tight_walk_ready_frontier_within_time {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (P : Fin D.N → Prop) (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hemit : ∀ x, H.Protected x → st.emitted x ≠ ⊤ →
      st.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ)) :
    ∀ {z y : Fin D.N} (q : D.Walk z y) (x : Fin D.N) (d0 : ℝ)
      (hi : H.initOffer x = (d0 : WithTop ℝ)) (p : D.Walk x z),
      ((d0 + (p.append q).len : ℝ) : WithTop ℝ) = targetDist phys H.sources (D.proj y) →
      StateGraph.Walk.StaysIn P q →
      st.emitted y = ⊤ →
      (st.emitted z ≠ ⊤ ∨ st.tent z ≤ ((d0 + p.len : ℝ) : WithTop ℝ)) →
      ∃ f, P f ∧ H.Protected f ∧ st.emitted f = ⊤ ∧
        st.tent f = targetDist phys H.sources (D.proj f) ∧
        targetDist phys H.sources (D.proj f) ≤ targetDist phys H.sources (D.proj y) := by
  intro z y q
  induction q with
  | nil z =>
    intro x d0 hi p ht hstay htop hposted
    have hpt := H.prefix_tight hi p (.nil z) ht
    refine ⟨z, hstay, ⟨{start := x, walk := p, startVal := d0, init_eq := hi, tight := hpt}⟩, htop, ?_, le_refl _⟩
    exact le_antisymm ((hposted.resolve_left (fun h => h htop)).trans_eq hpt) (hf.1 z)
  | @cons z mid y e hs hd rest ih =>
    intro x d0 hi p ht hstay htop hposted
    have hpt := H.prefix_tight hi p (.cons e hs hd rest) ht
    have hpz : H.Protected z := ⟨{start := x, walk := p, startVal := d0, init_eq := hi, tight := hpt}⟩
    by_cases hz : st.emitted z = ⊤
    · refine ⟨z, hstay.1, hpz, hz, le_antisymm
        ((hposted.resolve_left (fun h => h hz)).trans_eq hpt) (hf.1 z), ?_⟩
      rw [← hpt, ← ht, StateGraph.Walk.len_append]
      apply WithTop.coe_le_coe.mpr
      linarith [(.cons e hs hd rest : D.Walk z y).len_nonneg]
    · cases hem : st.emitted z with
      | top => exact False.elim (hz hem)
      | coe d =>
        have hval : d = d0 + p.len := by
          have heq := hemit z hpz hz
          rw [hem, ← hpt] at heq
          exact WithTop.coe_injective heq
        have heout : e ∈ D.outAdj z := (D.outAdj_mem z e).mpr hs
        have hn := hrelax z d hem e heout
        rw [hd] at hn
        let pnext : D.Walk x mid := p.append (.cons e hs hd (.nil mid))
        have hlen : pnext.len = p.len + D.len e := by
          simp only [pnext, StateGraph.Walk.len_append, StateGraph.Walk.len, add_zero]
        have ht' : ((d0 + (pnext.append rest).len : ℝ) : WithTop ℝ) =
            targetDist phys H.sources (D.proj y) := by
          rw [StateGraph.Walk.len_append, hlen]
          rw [StateGraph.Walk.len_append, StateGraph.Walk.len] at ht
          convert ht using 1 <;> congr 1 <;> ring
        apply ih x d0 hi pnext ht' hstay.2 htop
        rcases hn with hn | hn
        · exact Or.inl hn
        · right
          simpa only [hval, hlen, add_assoc] using hn

end SSSP.Evaluation
