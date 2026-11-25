import SSSP.Evaluation.TightFrontier
import SSSP.Evaluation.TightPathDecomposition
import SSSP.Evaluation.PortionTopology

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem tight_walk_ready_frontier_within {phys : Multigraph} {D : StateGraph phys}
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
        st.tent f = targetDist phys H.sources (D.proj f) := by
  intro z y q
  induction q with
  | nil z =>
    intro x d0 hi p ht hstay htop hposted
    have hpt := H.prefix_tight hi p (.nil z) ht
    refine ⟨z, hstay, ⟨{start := x, walk := p, startVal := d0, init_eq := hi, tight := hpt}⟩, htop, ?_⟩
    exact le_antisymm ((hposted.resolve_left (fun h => h htop)).trans_eq hpt) (hf.1 z)
  | @cons z mid y e hs hd rest ih =>
    intro x d0 hi p ht hstay htop hposted
    have hpt := H.prefix_tight hi p (.cons e hs hd rest) ht
    have hpz : H.Protected z := ⟨{start := x, walk := p, startVal := d0, init_eq := hi, tight := hpt}⟩
    by_cases hz : st.emitted z = ⊤
    · exact ⟨z, hstay.1, hpz, hz, le_antisymm
        ((hposted.resolve_left (fun h => h hz)).trans_eq hpt) (hf.1 z)⟩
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

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- An outstanding tight target has an exact outstanding entry and a tight suffix
inside the current hierarchy node. The prefix retains its original source witness. -/
structure ReadyTightSuffix {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (y : Fin D.N) where
  witness : H.TightWitness y
  entry : Fin D.N
  prefixWalk : D.Walk witness.start entry
  suffix : D.Walk entry y
  length_eq : witness.walk.len = prefixWalk.len + suffix.len
  inside : StateGraph.Walk.StaysIn (fun z => ONH.forest.IsAncestor X (ONH.leaf z)) suffix
  un_emitted : st.emitted entry = ⊤
  ready : st.tent entry = targetDist phys H.sources (D.proj entry)

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

abbrev AvailableSuffix {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (y : Fin D.N) := ReadyTightSuffix H st X y

/-- Find the first outstanding exact entry while retaining a complete tight suffix. -/
theorem availableSuffix_of_posted {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hemit : ∀ x, H.Protected x → st.emitted x ≠ ⊤ →
      st.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    (X : Fin ONH.K) {z y : Fin D.N} (q : D.Walk z y) :
    ∀ (w : H.TightWitness y) (p : D.Walk w.start z),
      w.walk.len = p.len + q.len →
      StateGraph.Walk.StaysIn (fun a => ONH.forest.IsAncestor X (ONH.leaf a)) q →
      st.emitted y = ⊤ →
      (st.emitted z ≠ ⊤ ∨ st.tent z ≤ ((w.startVal + p.len : ℝ) : WithTop ℝ)) →
      Nonempty (AvailableSuffix H st X y) := by
  induction q with
  | nil z =>
    intro w p hlen hstay htop hposted
    have ht : ((w.startVal + p.len : ℝ) : WithTop ℝ) = targetDist phys H.sources (D.proj z) := by
      have ht0 := w.tight
      rw [hlen] at ht0
      simpa only [StateGraph.Walk.len, add_zero] using ht0
    exact ⟨⟨w, z, p, .nil z, hlen, hstay, htop,
      le_antisymm ((hposted.resolve_left (fun h => h htop)).trans_eq ht) (hf.1 z)⟩⟩
  | @cons z mid y e hs hd rest ih =>
    intro w p hlen hstay htop hposted
    have hpt := H.prefix_tight w.init_eq p (.cons e hs hd rest) (by
      rw [StateGraph.Walk.len_append, ← hlen]; exact w.tight)
    have hpz : H.Protected z :=
      ⟨{start := w.start, walk := p, startVal := w.startVal, init_eq := w.init_eq, tight := hpt}⟩
    by_cases hz : st.emitted z = ⊤
    · exact ⟨⟨w, z, p, .cons e hs hd rest, hlen, hstay, hz,
        le_antisymm ((hposted.resolve_left (fun h => h hz)).trans_eq hpt) (hf.1 z)⟩⟩
    · cases hem : st.emitted z with
      | top => exact False.elim (hz hem)
      | coe d =>
        have hval : d = w.startVal + p.len := by
          have heq := hemit z hpz hz
          rw [hem, ← hpt] at heq
          exact WithTop.coe_injective heq
        have hn := hrelax z d hem e ((D.outAdj_mem z e).mpr hs)
        rw [hd] at hn
        let pnext := p.append (.cons e hs hd (.nil mid))
        have hnlen : pnext.len = p.len + D.len e := by
          simp only [pnext, StateGraph.Walk.len_append, StateGraph.Walk.len, add_zero]
        apply ih w pnext
        · rw [hnlen]
          simp only [StateGraph.Walk.len] at hlen
          linarith
        · exact hstay.2
        · exact htop
        · rcases hn with hn | hn
          · exact Or.inl hn
          · right
            simpa only [hval, hnlen, add_assoc] using hn

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Transfer availability to a child after its last-entrance predecessors have
been processed. The chronological rank proof supplies `hprocessed`. -/
theorem availableSuffix_child_of_crossings_processed
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hemit : ∀ x, H.Protected x → st.emitted x ≠ ⊤ →
      st.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    {X c : Fin ONH.K} {y : Fin D.N} (A : AvailableSuffix H st X y)
    (hy : ONH.forest.IsAncestor c (ONH.leaf y)) (htop : st.emitted y = ⊤)
    (hprocessed : ∀ (a b : Fin D.N) (pre : D.Walk A.entry a)
      (e : Fin D.M) (hs : D.src e = a) (hd : D.dst e = b) (post : D.Walk b y),
      ONH.forest.IsAncestor X (ONH.leaf a) →
      ONH.forest.IsAncestor X (ONH.leaf b) →
      ¬ ONH.forest.IsAncestor c (ONH.leaf a) →
      StateGraph.Walk.StaysIn (fun z => ONH.forest.IsAncestor c (ONH.leaf z)) post →
      A.suffix.len = pre.len + D.len e + post.len → st.emitted a ≠ ⊤) :
    Nonempty (AvailableSuffix H st c y) := by
  classical
  rcases StateGraph.Walk.staysIn_or_lastEntrance_ambient
    (fun z => ONH.forest.IsAncestor c (ONH.leaf z))
    (fun z => ONH.forest.IsAncestor X (ONH.leaf z)) A.suffix hy A.inside with
    hstay | ⟨a, b, pre, e, hs, hd, post, hna, hstay, hpreAmbient, hpostAmbient, haAmbient, hbAmbient, hlen⟩
  · exact ⟨{ A with inside := hstay }⟩
  · let pa := A.prefixWalk.append pre
    let qa : D.Walk a y := .cons e hs hd post
    have hsplit : A.witness.walk.len = pa.len + qa.len := by
      simp only [pa, qa, StateGraph.Walk.len_append, StateGraph.Walk.len]
      rw [A.length_eq, hlen]
      ring
    have hpa := H.protected_of_witness_split A.witness pa qa hsplit
    have hnot := hprocessed a b pre e hs hd post haAmbient hbAmbient hna hstay hlen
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
      apply availableSuffix_of_posted H st hf hemit hrelax c post A.witness pb
      · rw [hpb]
        simpa only [qa, StateGraph.Walk.len, add_assoc] using hsplit
      · exact hstay
      · exact htop
      · rcases hn with hn | hn
        · exact Or.inl hn
        · right
          simpa only [hdval, hpb, add_assoc] using hn

end SSSP.Evaluation
