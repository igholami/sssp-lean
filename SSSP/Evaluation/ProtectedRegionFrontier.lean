import SSSP.Evaluation.ProtectedOpening
import SSSP.Evaluation.TightFrontierTime

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Once last-entrance predecessors of a region are processed, every outstanding
tight target in the region has an exact outstanding offer in that region. This
applies both to a child and to a contiguous unregistered child run. -/
theorem region_ready_frontier_of_crossings_processed
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hemit : ∀ x, H.Protected x → st.emitted x ≠ ⊤ →
      st.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    {X : Fin ONH.K} {y : Fin D.N} (A : AvailableSuffix H st X y)
    (P : Fin D.N → Prop) [DecidablePred P] (hy : P y) (htop : st.emitted y = ⊤)
    (hprocessed : ∀ (a b : Fin D.N) (pre : D.Walk A.entry a)
      (e : Fin D.M) (hs : D.src e = a) (hd : D.dst e = b) (post : D.Walk b y),
      ONH.forest.IsAncestor X (ONH.leaf a) →
      ONH.forest.IsAncestor X (ONH.leaf b) → ¬ P a →
      StateGraph.Walk.StaysIn P post →
      A.suffix.len = pre.len + D.len e + post.len → st.emitted a ≠ ⊤) :
    ∃ f, P f ∧ H.Protected f ∧ st.emitted f = ⊤ ∧
      st.tent f = targetDist phys H.sources (D.proj f) ∧
      targetDist phys H.sources (D.proj f) ≤ targetDist phys H.sources (D.proj y) := by
  rcases StateGraph.Walk.staysIn_or_lastEntrance_ambient P
    (fun z => ONH.forest.IsAncestor X (ONH.leaf z)) A.suffix hy A.inside with
    hstay | ⟨a, b, pre, e, hs, hd, post, hna, hstay, _, _, haX, hbX, hlen⟩
  · apply tight_walk_ready_frontier_within_time H P st hf hemit hrelax A.suffix
      A.witness.start A.witness.startVal A.witness.init_eq A.prefixWalk
    · rw [StateGraph.Walk.len_append, ← A.length_eq]; exact A.witness.tight
    · exact hstay
    · exact htop
    · right; rw [A.ready, ← A.entry_tight]
  · let pa := A.prefixWalk.append pre
    let qa : D.Walk a y := .cons e hs hd post
    have hsplit : A.witness.walk.len = pa.len + qa.len := by
      simp only [pa, qa, StateGraph.Walk.len_append, StateGraph.Walk.len]
      rw [A.length_eq, hlen]; ring
    have hpa := H.protected_of_witness_split A.witness pa qa hsplit
    have hnot := hprocessed a b pre e hs hd post haX hbX hna hstay hlen
    cases hem : st.emitted a with
    | top => exact False.elim (hnot hem)
    | coe d =>
      have hpt := H.prefix_tight A.witness.init_eq pa qa (by
        rw [StateGraph.Walk.len_append, ← hsplit]; exact A.witness.tight)
      have hdval : d = A.witness.startVal + pa.len := by
        have heq := hemit a hpa hnot
        rw [hem, ← hpt] at heq
        exact WithTop.coe_injective heq
      have hn := hrelax a d hem e ((D.outAdj_mem a e).mpr hs)
      rw [hd] at hn
      let pb := pa.append (.cons e hs hd (.nil b))
      have hpb : pb.len = pa.len + D.len e := by
        simp only [pb, StateGraph.Walk.len_append, StateGraph.Walk.len, add_zero]
      apply tight_walk_ready_frontier_within_time H P st hf hemit hrelax post
        A.witness.start A.witness.startVal A.witness.init_eq pb
      · rw [StateGraph.Walk.len_append, hpb]
        have hlenAll : pa.len + D.len e + post.len = A.witness.walk.len := by
          simpa only [qa, StateGraph.Walk.len, add_assoc] using hsplit.symm
        rw [hlenAll]
        exact A.witness.tight
      · exact hstay
      · exact htop
      · rcases hn with hn | hn
        · exact Or.inl hn
        · right; simpa only [hdval, hpb, add_assoc] using hn

end SSSP.Evaluation
