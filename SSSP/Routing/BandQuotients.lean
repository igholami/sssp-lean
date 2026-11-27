import SSSP.Routing.SamplePrimitives
import SSSP.Routing.PivotGraph
import SSSP.Model.Graph
import SSSP.Primitives.TreeQueries
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-!
# Sample Graphs, Band Partition, Kruskal Merge Forest, Quotients `Q_a`, and Lemma 6.4

Formalizes `SampleGraph`, `BandPartition`, `SmallLargeUF`, `MergeForestData`,
`QuotientData`, **Lemma 6.4 (`lem_quotlift`)**, contraction sweep helpers,
and the 5-window total size bound `sum_quotient_sizes_le`.
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 4: Sample Graphs, Bands, Kruskal Merge Forest, Quotients `Q_a`, and Lemma 6.4 -/

/-- A positive-weight loopless simple sample graph on `t` vertices with an explicit edge list. -/
structure SampleGraph (t : ℕ) extends SimpleWeightedGraph t where
  edgeList : List (Fin t × Fin t)
  edgeList_nodup : (edgeList.map fun p => s(p.1, p.2)).Nodup
  mem_E_iff : ∀ e, e ∈ E ↔ ∃ p ∈ edgeList, s(p.1, p.2) = e

namespace SampleGraph

theorem edgeList_length {t : ℕ} (S : SampleGraph t) : S.edgeList.length = S.E.card := by
  have hset : S.E = (S.edgeList.map fun p => s(p.1, p.2)).toFinset := by
    ext e; simp [S.mem_E_iff]
  rw [hset, List.toFinset_card_of_nodup S.edgeList_nodup, List.length_map]

theorem edgeList_mem_E {t : ℕ} (S : SampleGraph t) {p : Fin t × Fin t} (hp : p ∈ S.edgeList) :
    s(p.1, p.2) ∈ S.E :=
  (S.mem_E_iff _).mpr ⟨p, hp, rfl⟩

theorem edgeList_ne {t : ℕ} (S : SampleGraph t) {p : Fin t × Fin t} (hp : p ∈ S.edgeList) :
    p.1 ≠ p.2 := by
  have hnd := S.loopless _ (S.edgeList_mem_E hp)
  intro heq; apply hnd; rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl

theorem edgeList_w_pos {t : ℕ} (S : SampleGraph t) {p : Fin t × Fin t} (hp : p ∈ S.edgeList) :
    0 < S.w s(p.1, p.2) :=
  S.w_pos _ (S.edgeList_mem_E hp)

end SampleGraph

/-! ### 4.1 Band Partition of Sorted Sample Edges -/

/-- Output of partitioning sorted sample edges into bands `[a, T * a)`. -/
structure BandPartition (t : ℕ) where
  anchors : List ℝ
  assigned : List (ℕ × Fin t × Fin t)

/-- Linear scan assigning sorted edges to bands `[a, T * a)`. -/
noncomputable def assignBandsAux {t : ℕ} (w : Sym2 (Fin t) → ℝ) (tExp : ℕ) :
    List (Fin t × Fin t) → Option (ℕ × ℝ) → List ℝ → List (ℕ × Fin t × Fin t) →
    Comp (BandPartition t)
  | [], _, anchorsRev, outRev =>
    Comp.emitN .arrayRead (anchorsRev.length + outRev.length)
      ⟨anchorsRev.reverse, outRev.reverse⟩
  | p :: rest, none, anchorsRev, outRev =>
    let wp := w s(p.1, p.2)
    Comp.bind (Comp.doubleReal tExp wp) fun Tmul =>
      assignBandsAux w tExp rest (some (anchorsRev.length, Tmul)) (wp :: anchorsRev)
        ((anchorsRev.length, p) :: outRev)
  | p :: rest, some (curIdx, curLim), anchorsRev, outRev =>
    let wp := w s(p.1, p.2)
    Comp.bind (Comp.realLt wp curLim) fun inBand =>
      if inBand then
        Comp.bind (Comp.emit .arrayWrite ((curIdx, p) :: outRev)) fun outRev' =>
          assignBandsAux w tExp rest (some (curIdx, curLim)) anchorsRev outRev'
      else
        Comp.bind (Comp.doubleReal tExp wp) fun Tmul =>
          assignBandsAux w tExp rest (some (anchorsRev.length, Tmul)) (wp :: anchorsRev)
            ((anchorsRev.length, p) :: outRev)

/-- Partition sorted sample edges into bands `[a, T * a)` using `T = TParam t`. -/
noncomputable def partitionBands {t : ℕ} (S : SampleGraph t) (sortedEdges : List (Fin t × Fin t)) :
    Comp (BandPartition t) :=
  assignBandsAux S.w (Nat.clog 2 (4 * t)) sortedEdges none [] []

/-- Invariant for `assignBandsAux`. -/
private structure BandInv {t : ℕ} (w : Sym2 (Fin t) → ℝ) (tExp : ℕ)
    (cur : Option (ℕ × ℝ)) (anchorsRev : List ℝ) (outRev : List (ℕ × Fin t × Fin t)) : Prop where
  anchors_pos : ∀ a ∈ anchorsRev, 0 < a
  anchors_step : ∀ i (hi : i + 1 < anchorsRev.length),
    (2 : ℝ) ^ tExp * anchorsRev.reverse[i]'(by simp; omega) ≤
      anchorsRev.reverse[i + 1]'(by simp; omega)
  out_spec : ∀ q ∈ outRev, ∃ hb : q.1 < anchorsRev.length,
    anchorsRev.reverse[q.1]'(by simpa) ≤ w s(q.2.1, q.2.2) ∧
    w s(q.2.1, q.2.2) < (2 : ℝ) ^ tExp * anchorsRev.reverse[q.1]'(by simpa)
  cur_spec : match cur with
    | none => anchorsRev = [] ∧ outRev = []
    | some (idx, lim) =>
      ∃ hlen : anchorsRev.length = idx + 1,
        lim = (2 : ℝ) ^ tExp * anchorsRev.reverse[idx]'(by simp [hlen])
  anchors_le_out : anchorsRev.length ≤ outRev.length

private theorem reverse_cons_getElem_lt {α : Type} (x : α) (xs : List α)
    (i : ℕ) (hi : i < xs.length) :
    (x :: xs).reverse[i]'(by simp; omega) = xs.reverse[i]'(by simpa) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simpa using hi)

private theorem reverse_cons_getElem_last {α : Type} (x : α) (xs : List α) :
    (x :: xs).reverse[xs.length]'(by simp) = x := by
  simp only [List.reverse_cons]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem assignBandsAux_spec {t : ℕ} (w : Sym2 (Fin t) → ℝ) (tExp : ℕ) (htExp : 1 ≤ tExp) :
    ∀ (es : List (Fin t × Fin t)) (cur : Option (ℕ × ℝ))
      (anchorsRev : List ℝ) (outRev : List (ℕ × Fin t × Fin t)),
      BandInv w tExp cur anchorsRev outRev →
      (∀ p ∈ es, 0 < w s(p.1, p.2)) →
      es.Pairwise (fun a b => w s(a.1, a.2) ≤ w s(b.1, b.2)) →
      (match cur with
       | none => True
       | some (idx, _) => ∀ p ∈ es, ∃ hidx : idx < anchorsRev.length,
           anchorsRev.reverse[idx]'(by simpa) ≤ w s(p.1, p.2)) →
      let res := (assignBandsAux w tExp es cur anchorsRev outRev).val
      res.anchors.length ≤ outRev.length + es.length ∧
      res.assigned.map Prod.snd = outRev.reverse.map Prod.snd ++ es ∧
      (∀ a ∈ res.anchors, 0 < a) ∧
      (∀ i (hi : i + 1 < res.anchors.length),
        (2 : ℝ) ^ tExp * res.anchors[i] ≤ res.anchors[i + 1]) ∧
      (∀ q ∈ res.assigned, ∃ hb : q.1 < res.anchors.length,
        res.anchors[q.1] ≤ w s(q.2.1, q.2.2) ∧
        w s(q.2.1, q.2.2) < (2 : ℝ) ^ tExp * res.anchors[q.1]) ∧
      (assignBandsAux w tExp es cur anchorsRev outRev).cost ≤
        (5 * tExp + 5) * es.length + 2 * outRev.length := by
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ tExp := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      _ ≤ (2 : ℝ) ^ tExp := pow_le_pow_right₀ (by norm_num) htExp
  intro es
  induction es with
  | nil =>
    intro cur anchorsRev outRev hinv _ _ _
    simp only [assignBandsAux, Comp.emitN_val, Comp.emitN_cost, List.length_reverse, List.length_nil,
      add_zero, List.append_nil]
    refine ⟨hinv.anchors_le_out, by simp, fun a ha => hinv.anchors_pos a (List.mem_reverse.mp ha),
      fun i hi => hinv.anchors_step i (by simpa using hi),
      fun q hq => by
        obtain ⟨hb, h1, h2⟩ := hinv.out_spec q (List.mem_reverse.mp hq)
        exact ⟨by simpa using hb, h1, h2⟩, ?_⟩
    have := hinv.anchors_le_out; omega
  | cons p rest ih =>
    intro cur anchorsRev outRev hinv hpos hsort hge
    have hwp : 0 < w s(p.1, p.2) := hpos p (List.mem_cons_self ..)
    obtain ⟨hp_le_rest, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have hpos_rest : ∀ q ∈ rest, 0 < w s(q.1, q.2) := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    cases cur with
    | none =>
      obtain ⟨rfl, rfl⟩ := hinv.cur_spec
      simp only [assignBandsAux, Comp.bind_val', Comp.bind_cost', Comp.doubleReal_val,
        Comp.doubleReal_cost, List.length_nil, List.length_cons]
      have hinv' : BandInv w tExp (some (0, (2 : ℝ) ^ tExp * w s(p.1, p.2)))
          [w s(p.1, p.2)] [(0, p)] := by
        refine ⟨by simp [hwp], fun i hi => by simp at hi, ?_, ⟨rfl, by simp⟩, by simp⟩
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨by simp, by simp, by simp; nlinarith⟩
      have hge' : ∀ q ∈ rest, ∃ hidx : 0 < ([w s(p.1, p.2)] : List ℝ).length,
          ([w s(p.1, p.2)] : List ℝ).reverse[0]'(by simpa) ≤ w s(q.1, q.2) :=
        fun q hq => ⟨by simp, by simpa using hp_le_rest q hq⟩
      have hih := ih (some (0, (2 : ℝ) ^ tExp * w s(p.1, p.2))) [w s(p.1, p.2)] [(0, p)]
        hinv' hpos_rest hrest_sort hge'
      refine ⟨by have := hih.1; simp only [List.length_singleton] at this; omega,
        by simpa using hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, ?_⟩
      have hc := hih.2.2.2.2.2
      simp only [List.length_singleton] at hc
      have hmul : (5 * tExp + 5) * (rest.length + 1) = (5 * tExp + 5) * rest.length + (5 * tExp + 5) := by ring
      omega
    | some pair =>
      rcases pair with ⟨curIdx, curLim⟩
      obtain ⟨hlen, hlim⟩ := hinv.cur_spec
      simp only [assignBandsAux, Comp.bind_val', Comp.bind_cost', Comp.realLt_cost, List.length_cons]
      by_cases hlt : w s(p.1, p.2) < curLim
      · have hdec : (Comp.realLt (w s(p.1, p.2)) curLim).val = true := by simp [Comp.realLt, hlt]
        simp only [hdec, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        have hinv' : BandInv w tExp (some (curIdx, curLim)) anchorsRev ((curIdx, p) :: outRev) := by
          refine ⟨hinv.anchors_pos, hinv.anchors_step, ?_, ⟨hlen, hlim⟩,
            by simp only [List.length_cons]; have := hinv.anchors_le_out; omega⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · obtain ⟨hidx, hle⟩ := hge p (List.mem_cons_self ..)
            refine ⟨hidx, hle, ?_⟩
            rw [← hlim]; exact hlt
          · exact hinv.out_spec q hq'
        have hge' : ∀ q ∈ rest, ∃ hidx : curIdx < anchorsRev.length,
            anchorsRev.reverse[curIdx]'(by simpa) ≤ w s(q.1, q.2) :=
          fun q hq => hge q (List.mem_cons_of_mem _ hq)
        have hih := ih (some (curIdx, curLim)) anchorsRev ((curIdx, p) :: outRev)
          hinv' hpos_rest hrest_sort hge'
        refine ⟨by have := hih.1; simp only [List.length_cons] at this ⊢; omega, ?_,
          hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, ?_⟩
        · have hm := hih.2.1
          simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append] at hm
          exact hm
        · have hc := hih.2.2.2.2.2
          simp only [List.length_cons] at hc
          have hmul : (5 * tExp + 5) * (rest.length + 1) = (5 * tExp + 5) * rest.length + (5 * tExp + 5) := by ring
          omega
      · have hdec : (Comp.realLt (w s(p.1, p.2)) curLim).val = false := by simp [Comp.realLt, hlt]
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
          Comp.doubleReal_val, Comp.doubleReal_cost]
        have hge_lim : curLim ≤ w s(p.1, p.2) := le_of_not_gt hlt
        set newAnch := w s(p.1, p.2) :: anchorsRev
        set newOut := (anchorsRev.length, p) :: outRev
        have hinv' : BandInv w tExp (some (anchorsRev.length, (2 : ℝ) ^ tExp * w s(p.1, p.2)))
            newAnch newOut := by
          refine ⟨fun a ha => by
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hwp
              · exact hinv.anchors_pos a ha',
            fun i hi => ?_, fun q hq => ?_,
            ⟨by simp [newAnch], by
              dsimp only [newAnch]
              rw [reverse_cons_getElem_last]⟩,
            by simp only [newAnch, newOut, List.length_cons]; have := hinv.anchors_le_out; omega⟩
          · simp only [newAnch, List.length_cons] at hi
            by_cases hi_lt : i + 1 < anchorsRev.length
            · dsimp only [newAnch]
              rw [reverse_cons_getElem_lt _ _ i (by omega), reverse_cons_getElem_lt _ _ (i + 1) hi_lt]
              exact hinv.anchors_step i hi_lt
            · have hi_eq : i = curIdx := by omega
              dsimp only [newAnch]
              rw [reverse_cons_getElem_lt _ _ i (by omega)]
              have hi1_eq : i + 1 = anchorsRev.length := by omega
              have hlast : (w s(p.1, p.2) :: anchorsRev).reverse[i + 1]'(by simp; omega) =
                  w s(p.1, p.2) := by
                have hgen : ∀ (k : ℕ) (hk : k < (w s(p.1, p.2) :: anchorsRev).reverse.length),
                    k = anchorsRev.length →
                    (w s(p.1, p.2) :: anchorsRev).reverse[k]'hk = w s(p.1, p.2) := by
                  intro k hk heq; subst heq; exact reverse_cons_getElem_last _ _
                exact hgen (i + 1) _ hi1_eq
              rw [hlast]
              have hcur : (2 : ℝ) ^ tExp * anchorsRev.reverse[i]'(by simp; omega) = curLim := by
                rw [hlim]; congr 2
              rw [hcur]; exact hge_lim
          · rcases List.mem_cons.mp hq with rfl | hq'
            · refine ⟨by simp [newAnch], ?_, ?_⟩
              · dsimp only [newAnch]; rw [reverse_cons_getElem_last]
              · dsimp only [newAnch]; rw [reverse_cons_getElem_last]; nlinarith
            · obtain ⟨hb, h1, h2⟩ := hinv.out_spec q hq'
              refine ⟨by simp [newAnch]; omega, ?_, ?_⟩
              · dsimp only [newAnch]; rw [reverse_cons_getElem_lt _ _ q.1 hb]; exact h1
              · dsimp only [newAnch]; rw [reverse_cons_getElem_lt _ _ q.1 hb]; exact h2
        have hge' : ∀ q ∈ rest, ∃ hidx : anchorsRev.length < newAnch.length,
            newAnch.reverse[anchorsRev.length]'(by simpa) ≤ w s(q.1, q.2) := by
          intro q hq
          refine ⟨by simp [newAnch], ?_⟩
          dsimp only [newAnch]
          rw [reverse_cons_getElem_last]
          exact hp_le_rest q hq
        have hih := ih (some (anchorsRev.length, (2 : ℝ) ^ tExp * w s(p.1, p.2))) newAnch newOut
          hinv' hpos_rest hrest_sort hge'
        refine ⟨?_, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, ?_⟩
        · have h1 : (assignBandsAux w tExp rest (some (anchorsRev.length, (2 : ℝ) ^ tExp * w s(p.1, p.2)))
              (w s(p.1, p.2) :: anchorsRev) ((anchorsRev.length, p) :: outRev)).val.anchors.length ≤
              outRev.length + 1 + rest.length := by simpa [newAnch, newOut] using hih.1
          omega
        · have hm := hih.2.1
          simp only [newOut, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append] at hm
          exact hm
        · have hc : (assignBandsAux w tExp rest (some (anchorsRev.length, (2 : ℝ) ^ tExp * w s(p.1, p.2)))
              (w s(p.1, p.2) :: anchorsRev) ((anchorsRev.length, p) :: outRev)).cost ≤
              (5 * tExp + 5) * rest.length + 2 * (outRev.length + 1) := by simpa [newAnch, newOut] using hih.2.2.2.2.2
          have hmul : (5 * tExp + 5) * (rest.length + 1) = (5 * tExp + 5) * rest.length + (5 * tExp + 5) := by ring
          omega

theorem partitionBands_spec {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (sortedEdges : List (Fin t × Fin t))
    (hperm : sortedEdges.Perm S.edgeList)
    (hsort : sortedEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2))) :
    let res := (partitionBands S sortedEdges).val
    res.anchors.length ≤ S.E.card ∧
    res.assigned.map Prod.snd = sortedEdges ∧
    (∀ a ∈ res.anchors, 0 < a) ∧
    (∀ i (hi : i + 1 < res.anchors.length),
      (TParam t : ℝ) * res.anchors[i] ≤ res.anchors[i + 1]) ∧
    (∀ q ∈ res.assigned, ∃ hb : q.1 < res.anchors.length,
      res.anchors[q.1] ≤ S.w s(q.2.1, q.2.2) ∧
      S.w s(q.2.1, q.2.2) < (TParam t : ℝ) * res.anchors[q.1]) ∧
    (partitionBands S sortedEdges).cost ≤ (5 * uParam t + 15) * S.E.card := by
  have htExp : 1 ≤ Nat.clog 2 (4 * t) := Nat.clog_pos (by norm_num) (by omega)
  have hpos : ∀ p ∈ sortedEdges, 0 < S.w s(p.1, p.2) :=
    fun p hp => S.edgeList_w_pos (hperm.subset hp)
  have hinv0 : BandInv S.w (Nat.clog 2 (4 * t)) none [] [] :=
    ⟨by simp, fun _ hi => by simp at hi, by simp, ⟨rfl, rfl⟩, by simp⟩
  have hspec := assignBandsAux_spec S.w (Nat.clog 2 (4 * t)) htExp sortedEdges none [] []
    hinv0 hpos hsort trivial
  have hlen : sortedEdges.length = S.E.card := by rw [hperm.length_eq, S.edgeList_length]
  have hTcast : ((2 : ℝ) ^ Nat.clog 2 (4 * t)) = (TParam t : ℝ) := by
    unfold TParam; norm_cast
  have hclog : Nat.clog 2 (4 * t) ≤ uParam t + 2 := clog_TParam_le ht
  unfold partitionBands
  refine ⟨by have := hspec.1; simp only [List.length_nil, zero_add] at this; omega,
    by simpa using hspec.2.1,
    hspec.2.2.1,
    fun i hi => by rw [← hTcast]; exact hspec.2.2.2.1 i hi,
    fun q hq => by
      obtain ⟨hb, h1, h2⟩ := hspec.2.2.2.2.1 q hq
      exact ⟨hb, h1, by rwa [← hTcast]⟩,
    ?_⟩
  have hc := hspec.2.2.2.2.2
  simp only [List.length_nil, mul_zero, add_zero, hlen] at hc
  exact le_trans hc (Nat.mul_le_mul_right _ (by omega))

/-- Geometric separation of band anchors: `T^(j - i) * a_i ≤ a_j` for `i ≤ j`. -/
theorem anchors_pow_ratio {anchors : List ℝ} {T : ℝ} (hT : 0 < T)
    (hstep : ∀ i (hi : i + 1 < anchors.length), T * anchors[i] ≤ anchors[i + 1]) :
    ∀ {i j : ℕ} (hi : i < anchors.length) (hj : j < anchors.length),
      i ≤ j → T ^ (j - i) * anchors[i] ≤ anchors[j] := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik; simp
    · have hik' : i ≤ k := by omega
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, pow_succ]
      have hk_lt : k < anchors.length := by omega
      have h1 := ih hk_lt hik'
      have h2 := hstep k hj
      calc (T ^ (k - i) * T) * anchors[i]
          = T * (T ^ (k - i) * anchors[i]) := by ring
        _ ≤ T * anchors[k] := mul_le_mul_of_nonneg_left h1 (le_of_lt hT)
        _ ≤ anchors[k + 1] := h2

/-- **Five-Window Bound (Section 6.2)**: if band anchors increase by factor `T ≥ 2`,
any positive weight `w` falls in `[a_b / T^2, T^2 * a_b]` for at most `5` bands `b`. -/
theorem card_bands_containing_weight_le_five {anchors : List ℝ} {T w : ℝ}
    (hT : 2 ≤ T) (hw : 0 < w) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), T * anchors[i] ≤ anchors[i + 1]) :
    (Finset.univ.filter fun b : Fin anchors.length =>
      anchors[b.val] / T ^ 2 ≤ w ∧ w ≤ T ^ 2 * anchors[b.val]).card ≤ 5 := by
  set S := Finset.univ.filter fun b : Fin anchors.length =>
    anchors[b.val] / T ^ 2 ≤ w ∧ w ≤ T ^ 2 * anchors[b.val]
  by_cases hne : S.Nonempty
  · let bMin := S.min' hne
    let bMax := S.max' hne
    have hmin_mem : bMin ∈ S := Finset.min'_mem S hne
    have hmax_mem : bMax ∈ S := Finset.max'_mem S hne
    have hle : bMin ≤ bMax := Finset.min'_le S bMax hmax_mem
    have hmin_spec := (Finset.mem_filter.mp hmin_mem).2
    have hmax_spec := (Finset.mem_filter.mp hmax_mem).2
    have hTpos : 0 < T := by linarith
    have hT2pos : 0 < T ^ 2 := by positivity
    have hratio := anchors_pow_ratio hTpos hstep bMin.isLt bMax.isLt hle
    have hamin_pos : 0 < anchors[bMin.val] := hpos _ (List.getElem_mem bMin.isLt)
    have hamax_le : anchors[bMax.val] ≤ T ^ 4 * anchors[bMin.val] := by
      have h1 : anchors[bMax.val] ≤ T ^ 2 * w := by
        have := (div_le_iff₀ hT2pos).mp hmax_spec.1
        linarith
      have h2 : T ^ 2 * w ≤ T ^ 2 * (T ^ 2 * anchors[bMin.val]) :=
        mul_le_mul_of_nonneg_left hmin_spec.2 (le_of_lt hT2pos)
      linarith [show T ^ 2 * (T ^ 2 * anchors[bMin.val]) = T ^ 4 * anchors[bMin.val] by ring]
    have hpow_le : T ^ (bMax.val - bMin.val) ≤ T ^ 4 := by
      nlinarith
    have hdiff : bMax.val - bMin.val ≤ 4 := by
      by_contra hgt
      push Not at hgt
      have h5 : 5 ≤ bMax.val - bMin.val := by omega
      have hpow5 : T ^ 5 ≤ T ^ (bMax.val - bMin.val) :=
        pow_le_pow_right₀ (by linarith) h5
      have hT4_pos : 0 < T ^ 4 := by positivity
      have hT5 : T ^ 4 * 2 ≤ T ^ 5 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hT (le_of_lt hT4_pos)
      linarith
    have hsub : S.image Fin.val ⊆ Finset.Icc bMin.val bMax.val := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S b hb, Finset.le_max' S b hb⟩
    have hcard : S.card ≤ (Finset.Icc bMin.val bMax.val).card := by
      rw [← Finset.card_image_of_injective S Fin.val_injective]
      exact Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-! ### 4.2 Smaller-to-Larger Component Tracker (`SmallLargeUF`) -/

/-- Smaller-to-larger relabeling union-find state on `Fin t`. -/
structure SmallLargeUF (t : ℕ) where
  comp : Fin t → Fin t
  members : Fin t → List (Fin t)
  numComps : ℕ

def slInit (t : ℕ) : SmallLargeUF t where
  comp := fun v => v
  members := fun v => [v]
  numComps := t

/-- Well-formedness invariant of `SmallLargeUF t` tracking equivalence classes of edge set `E`. -/
structure SLInv {t : ℕ} (E : Finset (Sym2 (Fin t))) (st : SmallLargeUF t) : Prop where
  comp_idem : ∀ v, st.comp (st.comp v) = st.comp v
  mem_iff : ∀ c v, v ∈ st.members c ↔ st.comp v = c
  members_nodup : ∀ c, (st.members c).Nodup
  equiv_reach : ∀ x y, st.comp x = st.comp y ↔ SubReachable E x y
  numComps_eq : st.numComps = (Finset.univ.filter fun c : Fin t => st.comp c = c).card

/-- Relabel every vertex in `xs` to component `target`, costing `2 * xs.length` ops. -/
def relabelList {t : ℕ} (comp : Fin t → Fin t) (target : Fin t) :
    List (Fin t) → Comp (Fin t → Fin t)
  | [] => Comp.pure comp
  | x :: xs =>
    Comp.bind (Comp.emitN .arrayWrite 2 (Function.update comp x target)) fun comp' =>
      relabelList comp' target xs

theorem relabelList_val {t : ℕ} (comp : Fin t → Fin t) (target : Fin t) :
    ∀ xs : List (Fin t), ∀ v : Fin t,
      (relabelList comp target xs).val v = if v ∈ xs then target else comp v
  | [], v => by simp [relabelList]
  | x :: xs, v => by
    unfold relabelList
    simp only [Comp.bind_val', Comp.emitN_val, List.mem_cons]
    rw [relabelList_val _ target xs v]
    by_cases hxs : v ∈ xs
    · simp [hxs]
    · by_cases hvx : v = x
      · subst hvx; simp [hxs]
      · simp [hxs, hvx, Function.update_of_ne hvx]

theorem relabelList_cost {t : ℕ} (comp : Fin t → Fin t) (target : Fin t) :
    ∀ xs : List (Fin t), (relabelList comp target xs).cost = 2 * xs.length
  | [] => rfl
  | x :: xs => by
    unfold relabelList
    simp only [Comp.bind_cost', Comp.emitN_cost, List.length_cons]
    rw [relabelList_cost _ target xs]; omega

/-- Merge components of `u` and `v` by relabeling the smaller list, returning
`(merged?, winnerComp, loserComp, newState)`. -/
def slUnion {t : ℕ} (st : SmallLargeUF t) (u v : Fin t) :
    Comp (Bool × Fin t × Fin t × SmallLargeUF t) :=
  Comp.bind (Comp.emitN .arrayRead 2 (st.comp u, st.comp v)) fun cs =>
    if cs.1 = cs.2 then
      Comp.emit .branch (false, cs.1, cs.2, st)
    else
      let c1 := cs.1
      let c2 := cs.2
      Comp.bind (Comp.emitN .arrayRead 2 ((st.members c1).length, (st.members c2).length)) fun lens =>
        if lens.1 ≤ lens.2 then
          Comp.bind (relabelList st.comp c2 (st.members c1)) fun comp' =>
            let mems' := Function.update (Function.update st.members c2 (st.members c1 ++ st.members c2)) c1 []
            Comp.emitN .arrayWrite 3 (true, c2, c1, ⟨comp', mems', st.numComps - 1⟩)
        else
          Comp.bind (relabelList st.comp c1 (st.members c2)) fun comp' =>
            let mems' := Function.update (Function.update st.members c1 (st.members c2 ++ st.members c1)) c2 []
            Comp.emitN .arrayWrite 3 (true, c1, c2, ⟨comp', mems', st.numComps - 1⟩)

/-- Potential for amortized smaller-to-larger analysis:
`∑ v, (⌈log₂(t + 1)⌉ - ⌊log₂ |members(comp v)|⌋)`. -/
def slPotential {t : ℕ} (st : SmallLargeUF t) : ℕ :=
  ∑ v : Fin t, (Nat.clog 2 (t + 1) - Nat.log 2 (st.members (st.comp v)).length)

theorem slInit_inv (t : ℕ) : SLInv (∅ : Finset (Sym2 (Fin t))) (slInit t) := by
  refine ⟨fun _ => rfl, fun c v => by simp [slInit, eq_comm], fun _ => List.nodup_singleton _,
    fun x y => ?_, by simp [slInit]⟩
  simp only [slInit]
  constructor
  · rintro rfl; exact subReachable_refl ∅ x
  · rintro ⟨p⟩
    cases p with
    | nil _ => rfl
    | cons h _ => simp at h

theorem slPotential_le {t : ℕ} (st : SmallLargeUF t) :
    slPotential st ≤ t * Nat.clog 2 (t + 1) := by
  unfold slPotential
  calc ∑ v : Fin t, (Nat.clog 2 (t + 1) - Nat.log 2 (st.members (st.comp v)).length)
      ≤ ∑ _v : Fin t, Nat.clog 2 (t + 1) := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = t * Nat.clog 2 (t + 1) := by simp

private theorem subReachable_insert_iff {t : ℕ} (E : Finset (Sym2 (Fin t))) (u v x y : Fin t) :
    SubReachable (insert s(u, v) E) x y ↔
      SubReachable E x y ∨
      (SubReachable E x u ∧ SubReachable E v y) ∨
      (SubReachable E x v ∧ SubReachable E u y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil z => exact Or.inl (subReachable_refl E z)
    | @cons a b c hab rest ih =>
      rcases Finset.mem_insert.mp hab with heq | hE
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨subReachable_refl E a, h⟩)
          · exact Or.inr (Or.inl ⟨subReachable_refl E a, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨subReachable_refl E a, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨subReachable_refl E a, h2⟩)
      · have hstep : SubReachable E a b := ⟨.cons hE (.nil b)⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (subReachable_trans hstep h)
        · exact Or.inr (Or.inl ⟨subReachable_trans hstep h1, h2⟩)
        · exact Or.inr (Or.inr ⟨subReachable_trans hstep h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨p⟩ := h
      exact ⟨p.lift (Finset.subset_insert _ _)⟩
    · obtain ⟨p1⟩ := h1; obtain ⟨p2⟩ := h2
      exact ⟨(p1.lift (Finset.subset_insert _ _)).append
        (.cons (Finset.mem_insert_self _ _) (p2.lift (Finset.subset_insert _ _)))⟩
    · obtain ⟨p1⟩ := h1; obtain ⟨p2⟩ := h2
      have hvu : s(v, u) ∈ insert s(u, v) E := by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
      exact ⟨(p1.lift (Finset.subset_insert _ _)).append
        (.cons hvu (p2.lift (Finset.subset_insert _ _)))⟩

/-- Core specification of one smaller-to-larger union step (exact invariant + amortized cost). -/
theorem slUnion_spec {t : ℕ} {E : Finset (Sym2 (Fin t))} {st : SmallLargeUF t}
    (hinv : SLInv E st) (u v : Fin t) :
    let res := (slUnion st u v).val
    let merged := res.1
    let win := res.2.1
    let lose := res.2.2.1
    let st' := res.2.2.2
    SLInv (insert s(u, v) E) st' ∧
    (merged = true ↔ st.comp u ≠ st.comp v) ∧
    (merged = false → st' = st) ∧
    (merged = true →
      ((win = st.comp u ∧ lose = st.comp v) ∨ (win = st.comp v ∧ lose = st.comp u)) ∧
      win ≠ lose ∧
      st'.numComps + 1 = st.numComps ∧
      (∀ x, st'.comp x = if st.comp x = lose then win else st.comp x)) ∧
    (slUnion st u v).cost + 2 * slPotential st' ≤ 7 + 2 * slPotential st := by
  have hmerge_core : ∀ (win lose : Fin t),
      ((win = st.comp u ∧ lose = st.comp v) ∨ (win = st.comp v ∧ lose = st.comp u)) →
      win ≠ lose →
      (st.members lose).length ≤ (st.members win).length →
      let comp' := (relabelList st.comp win (st.members lose)).val
      let mems' := Function.update (Function.update st.members win (st.members lose ++ st.members win)) lose []
      let st' : SmallLargeUF t := ⟨comp', mems', st.numComps - 1⟩
      SLInv (insert s(u, v) E) st' ∧
      st'.numComps + 1 = st.numComps ∧
      (∀ x, st'.comp x = if st.comp x = lose then win else st.comp x) ∧
      2 * (st.members lose).length + 2 * slPotential st' ≤ 2 * slPotential st := by
    intro win lose hpair hne hlen_le
    set comp' := (relabelList st.comp win (st.members lose)).val
    set mems' := Function.update (Function.update st.members win (st.members lose ++ st.members win)) lose []
    set st' : SmallLargeUF t := ⟨comp', mems', st.numComps - 1⟩
    have hwin_id : st.comp win = win := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hinv.comp_idem _
    have hlose_id : st.comp lose = lose := by
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hinv.comp_idem _
    have hcomp' : ∀ x, st'.comp x = if st.comp x = lose then win else st.comp x := by
      intro x
      dsimp only [st', comp']
      rw [relabelList_val]
      by_cases hx : x ∈ st.members lose
      · simp [hx, (hinv.mem_iff lose x).mp hx]
      · have hne_l : st.comp x ≠ lose := fun h => hx ((hinv.mem_iff lose x).mpr h)
        simp [hx, hne_l]
    have hcomp'_idem : ∀ x, st'.comp (st'.comp x) = st'.comp x := by
      intro x; rw [hcomp' x]
      split_ifs with h1
      · rw [hcomp' win, hwin_id]; simp [hne]
      · rw [hcomp' (st.comp x), hinv.comp_idem x]; simp [h1]
    have hmem'_iff : ∀ c x, x ∈ st'.members c ↔ st'.comp x = c := by
      intro c x
      change x ∈ mems' c ↔ st'.comp x = c
      dsimp only [mems']
      by_cases hcl : c = lose
      · subst hcl
        simp only [Function.update_self, List.not_mem_nil, false_iff]
        rw [hcomp' x]; split_ifs with hx
        · exact hne
        · exact hx
      · simp only [Function.update_of_ne hcl]
        by_cases hcw : c = win
        · subst hcw
          simp only [Function.update_self, List.mem_append, hinv.mem_iff]
          rw [hcomp' x]; split_ifs with hx <;> simp [hx]
        · simp only [Function.update_of_ne hcw, hinv.mem_iff]
          rw [hcomp' x]; split_ifs with hx
          · constructor
            · intro h; exact absurd (h.symm.trans hx) hcl
            · intro h; exact absurd h.symm hcw
          · rfl
    have hnodup' : ∀ c, (st'.members c).Nodup := by
      intro c
      dsimp only [st', mems']
      by_cases hcl : c = lose
      · subst hcl; simp
      · simp only [Function.update_of_ne hcl]
        by_cases hcw : c = win
        · subst hcw
          simp only [Function.update_self, List.nodup_append]
          refine ⟨hinv.members_nodup lose, hinv.members_nodup c, fun a ha b hb heq => ?_⟩
          subst heq
          rw [hinv.mem_iff] at ha hb
          exact hne (hb.symm.trans ha)
        · simp only [Function.update_of_ne hcw]; exact hinv.members_nodup c
    have hequiv' : ∀ x y, st'.comp x = st'.comp y ↔ SubReachable (insert s(u, v) E) x y := by
      intro x y
      rw [subReachable_insert_iff, ← hinv.equiv_reach x y, ← hinv.equiv_reach x u,
          ← hinv.equiv_reach v y, ← hinv.equiv_reach x v, ← hinv.equiv_reach u y]
      rw [hcomp' x, hcomp' y]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hx : st.comp x = st.comp v <;> by_cases hy : st.comp y = st.comp v
        · rw [if_pos hx, if_pos hy]; exact ⟨fun _ => Or.inl (hx.trans hy.symm), fun _ => rfl⟩
        · rw [if_pos hx, if_neg hy]
          exact ⟨fun h => Or.inr (Or.inr ⟨hx, h⟩), by
            rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact absurd (h.symm.trans hx) hy
            · exact absurd (hx.symm.trans h1) hne.symm
            · exact h2⟩
        · rw [if_neg hx, if_pos hy]
          exact ⟨fun h => Or.inr (Or.inl ⟨h, hy.symm⟩), by
            rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact absurd (h.trans hy) hx
            · exact h1
            · exact absurd (h2.trans hy) hne⟩
        · rw [if_neg hx, if_neg hy]
          exact ⟨Or.inl, by
            rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact h
            · exact absurd h2.symm hy
            · exact absurd h1 hx⟩
      · by_cases hx : st.comp x = st.comp u <;> by_cases hy : st.comp y = st.comp u
        · rw [if_pos hx, if_pos hy]; exact ⟨fun _ => Or.inl (hx.trans hy.symm), fun _ => rfl⟩
        · rw [if_pos hx, if_neg hy]
          exact ⟨fun h => Or.inr (Or.inl ⟨hx, h⟩), by
            rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact absurd (h.symm.trans hx) hy
            · exact h2
            · exact absurd (hx.symm.trans h1) hne.symm⟩
        · rw [if_neg hx, if_pos hy]
          exact ⟨fun h => Or.inr (Or.inr ⟨h, hy.symm⟩), by
            rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact absurd (h.trans hy) hx
            · exact absurd (h2.trans hy) hne
            · exact h1⟩
        · rw [if_neg hx, if_neg hy]
          exact ⟨Or.inl, by
            rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exact h
            · exact absurd h1 hx
            · exact absurd h2.symm hy⟩
    have hroots_eq : (Finset.univ.filter fun c : Fin t => st.comp c = c) =
        insert lose (Finset.univ.filter fun c : Fin t => st'.comp c = c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [hcomp' c]
      by_cases hcl : c = lose
      · subst hcl; simp [hlose_id]
      · simp only [hcl, false_or]
        split_ifs with h1
        · exact ⟨fun h => absurd (h1.symm.trans h) (Ne.symm hcl), fun h => by rw [← h] at h1; exact absurd (hwin_id.symm.trans h1) hne⟩
        · rfl
    have hlose_not : lose ∉ Finset.univ.filter (fun c : Fin t => st'.comp c = c) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcomp' lose, hlose_id]; simp [hne]
    have hcard_drop : (Finset.univ.filter fun c : Fin t => st'.comp c = c).card + 1 = st.numComps := by
      rw [hinv.numComps_eq, hroots_eq, Finset.card_insert_of_notMem hlose_not]
    have hnum_drop : st'.numComps + 1 = st.numComps := by dsimp only [st']; omega
    have hnum_eq : st'.numComps = (Finset.univ.filter fun c : Fin t => st'.comp c = c).card := by
      omega
    have hpot : 2 * (st.members lose).length + 2 * slPotential st' ≤ 2 * slPotential st := by
      set C := Nat.clog 2 (t + 1)
      have hlen_le_t : ∀ c, (st'.members c).length ≤ t := fun c => by
        have := (hnodup' c).length_le_card; simpa using this
      have hdrop_pt : ∀ x : Fin t,
          (C - Nat.log 2 (st'.members (st'.comp x)).length) +
            (if st.comp x = lose then 1 else 0) ≤
          C - Nat.log 2 (st.members (st.comp x)).length := by
        intro x
        by_cases hxl : st.comp x = lose
        · simp only [hxl, ↓reduceIte]
          have hcx : st'.comp x = win := by rw [hcomp' x, if_pos hxl]
          rw [hcx]
          have hmlen : (st'.members win).length = (st.members lose).length + (st.members win).length := by
            dsimp only [st', mems']
            rw [Function.update_of_ne hne, Function.update_self, List.length_append]
          have hpos_l : 0 < (st.members lose).length := by
            apply List.length_pos_of_mem (a := x); rw [hinv.mem_iff]; exact hxl
          have hdouble : 2 * (st.members lose).length ≤ (st'.members win).length := by omega
          have hlog_inc : Nat.log 2 (st.members lose).length + 1 ≤ Nat.log 2 (st'.members win).length := by
            calc Nat.log 2 (st.members lose).length + 1
                = Nat.log 2 ((st.members lose).length * 2) :=
                  (Nat.log_mul_base (by norm_num) (by omega)).symm
              _ = Nat.log 2 (2 * (st.members lose).length) := by rw [mul_comm]
              _ ≤ Nat.log 2 (st'.members win).length := Nat.log_mono_right hdouble
          have hlog_le_C : Nat.log 2 (st'.members win).length ≤ C := by
            have h1 : (st'.members win).length ≤ t := hlen_le_t win
            have h2 : t + 1 ≤ 2 ^ C := Nat.le_pow_clog (by norm_num : 1 < 2) (t + 1)
            have hlt : (st'.members win).length < 2 ^ C := by omega
            by_cases h0 : (st'.members win).length = 0
            · rw [h0]; simp
            · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hlt)
          omega
        · simp only [hxl, ↓reduceIte, add_zero]
          have hcx : st'.comp x = st.comp x := by rw [hcomp' x, if_neg hxl]
          rw [hcx]
          have hgrow : (st.members (st.comp x)).length ≤ (st'.members (st.comp x)).length := by
            dsimp only [st', mems']
            rw [Function.update_of_ne hxl]
            by_cases hxw : st.comp x = win
            · rw [hxw, Function.update_self, List.length_append]; omega
            · rw [Function.update_of_ne hxw]
          have := Nat.log_mono_right (b := 2) hgrow
          omega
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hdrop_pt x
      rw [Finset.sum_add_distrib] at hsum
      have hcard_lose : (∑ x : Fin t, if st.comp x = lose then 1 else 0) = (st.members lose).length := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hset : (Finset.univ.filter fun x : Fin t => st.comp x = lose) = (st.members lose).toFinset := by
          ext x; simp [hinv.mem_iff]
        rw [hset, List.toFinset_card_of_nodup (hinv.members_nodup lose)]
      have hsum' : slPotential st' + (st.members lose).length ≤ slPotential st := by
        unfold slPotential
        change (∑ v : Fin t, (C - Nat.log 2 (st'.members (st'.comp v)).length)) +
          (st.members lose).length ≤
          ∑ v : Fin t, (C - Nat.log 2 (st.members (st.comp v)).length)
        rw [← hcard_lose]; exact hsum
      omega
    exact ⟨⟨hcomp'_idem, hmem'_iff, hnodup', hequiv', hnum_eq⟩, hnum_drop, hcomp', hpot⟩
  unfold slUnion
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  by_cases heq : st.comp u = st.comp v
  · simp only [heq, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
    have hreach_uv : SubReachable E u v := (hinv.equiv_reach u v).mp heq
    have hinv' : SLInv (insert s(u, v) E) st := by
      refine ⟨hinv.comp_idem, hinv.mem_iff, hinv.members_nodup, fun x y => ?_, hinv.numComps_eq⟩
      rw [hinv.equiv_reach x y, subReachable_insert_iff]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact subReachable_trans (subReachable_trans h1 hreach_uv) h2
        · exact subReachable_trans (subReachable_trans h1 (subReachable_symm hreach_uv)) h2
    refine ⟨hinv', by simp [heq], fun _ => trivial, fun h => Bool.noConfusion h, by omega⟩
  · simp only [heq, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
    by_cases hlen : (st.members (st.comp u)).length ≤ (st.members (st.comp v)).length
    · simp only [hlen, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      have hcore := hmerge_core (st.comp v) (st.comp u) (Or.inr ⟨rfl, rfl⟩) (Ne.symm heq) hlen
      refine ⟨hcore.1, by simp [heq], fun h => Bool.noConfusion h,
        fun _ => ⟨Or.inr ⟨trivial, trivial⟩, Ne.symm heq, hcore.2.1, hcore.2.2.1⟩, ?_⟩
      rw [relabelList_cost]
      have := hcore.2.2.2
      omega
    · simp only [hlen, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      have hlen' : (st.members (st.comp v)).length ≤ (st.members (st.comp u)).length := by omega
      have hcore := hmerge_core (st.comp u) (st.comp v) (Or.inl ⟨rfl, rfl⟩) heq hlen'
      refine ⟨hcore.1, by simp [heq], fun h => Bool.noConfusion h,
        fun _ => ⟨Or.inl ⟨trivial, trivial⟩, heq, hcore.2.1, hcore.2.2.1⟩, ?_⟩
      rw [relabelList_cost]
      have := hcore.2.2.2
      omega

/-! ### 4.3 Kruskal Merge Forest and Minimum Path Bottleneck -/

/-- State of Kruskal's merge-forest construction on `t` vertices (`2 * t` forest nodes). -/
structure KruskalState (t : ℕ) where
  uf : SmallLargeUF t
  compRoot : Fin t → Fin (2 * t)
  parent : Fin (2 * t) → Option (Fin (2 * t))
  mergeWeight : Fin (2 * t) → ℝ
  mergeBand : Fin (2 * t) → ℕ
  nextNode : ℕ
  forestRev : List (Fin t × Fin t)

def kruskalInit (t : ℕ) : KruskalState t where
  uf := slInit t
  compRoot := fun v => ⟨v.val, by omega⟩
  parent := fun _ => none
  mergeWeight := fun _ => 0
  mergeBand := fun _ => 0
  nextNode := t
  forestRev := []

/-- Process sorted band-assigned edges to construct the Kruskal merge forest. -/
noncomputable def kruskalLoop {t : ℕ} (w : Sym2 (Fin t) → ℝ) :
    KruskalState t → List (ℕ × Fin t × Fin t) → Comp (KruskalState t)
  | st, [] => Comp.pure st
  | st, (b, u, v) :: rest =>
    Comp.bind (slUnion st.uf u v) fun res =>
      if res.1 then
        if hlt : st.nextNode < 2 * t then
          let win := res.2.1
          let lose := res.2.2.1
          let uf' := res.2.2.2
          let nid : Fin (2 * t) := ⟨st.nextNode, hlt⟩
          let r1 := st.compRoot win
          let r2 := st.compRoot lose
          let par' := Function.update (Function.update st.parent r1 (some nid)) r2 (some nid)
          Comp.bind (Comp.emitN .arrayWrite 6
            ({ uf := uf'
               compRoot := Function.update st.compRoot win nid
               parent := par'
               mergeWeight := Function.update st.mergeWeight nid (w s(u, v))
               mergeBand := Function.update st.mergeBand nid b
               nextNode := st.nextNode + 1
               forestRev := (u, v) :: st.forestRev } : KruskalState t)) fun st' =>
            kruskalLoop w st' rest
        else
          kruskalLoop w { st with uf := res.2.2.2 } rest
      else
        kruskalLoop w st rest

/-- Compute depths top-down for a parent function where `parent x = some p → x.val < p.val`. -/
def computeDepthDown {k : ℕ} (parent : Fin k → Option (Fin k)) :
    (i : ℕ) → i ≤ k → (Fin k → ℕ) → Comp (Fin k → ℕ)
  | 0, _, dep => Comp.pure dep
  | i + 1, hi, dep =>
    let x : Fin k := ⟨i, hi⟩
    Comp.bind (Comp.emit .arrayRead (parent x)) fun px =>
      match px with
      | none =>
        Comp.bind (Comp.emit .arrayWrite (Function.update dep x 0)) fun dep' =>
          computeDepthDown parent i (by omega) dep'
      | some p =>
        Comp.bind (Comp.emitN .arrayRead 2 (dep p + 1)) fun d =>
          Comp.bind (Comp.emit .arrayWrite (Function.update dep x d)) fun dep' =>
            computeDepthDown parent i (by omega) dep'

theorem computeDepthDown_spec {k : ℕ} (parent : Fin k → Option (Fin k))
    (hinc : ∀ x p, parent x = some p → x.val < p.val) :
    ∀ (i : ℕ) (hi : i ≤ k) (dep : Fin k → ℕ),
      (∀ x : Fin k, i ≤ x.val → parent x = none → dep x = 0) →
      (∀ x p : Fin k, i ≤ x.val → parent x = some p → dep x = dep p + 1) →
      let dep' := (computeDepthDown parent i hi dep).val
      (∀ x : Fin k, parent x = none → dep' x = 0) ∧
      (∀ x p : Fin k, parent x = some p → dep' x = dep' p + 1) ∧
      (computeDepthDown parent i hi dep).cost ≤ 4 * i := by
  intro i
  induction i with
  | zero =>
    intro hi dep h0 h1
    simp only [computeDepthDown, Comp.pure_val, Comp.pure_cost, mul_zero, le_refl, and_true]
    exact ⟨fun x => h0 x (Nat.zero_le _), fun x p => h1 x p (Nat.zero_le _)⟩
  | succ i ih =>
    intro hi dep h0 h1
    unfold computeDepthDown
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    let xi : Fin k := ⟨i, hi⟩
    cases hpx : parent xi with
    | none =>
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      set dep1 := Function.update dep xi 0
      have h0' : ∀ x : Fin k, i ≤ x.val → parent x = none → dep1 x = 0 := by
        intro x hx hpx'
        by_cases hxi : x = xi
        · subst hxi; simp [dep1]
        · simp only [dep1, Function.update_of_ne hxi]
          have : i + 1 ≤ x.val := by
            have : x.val ≠ i := fun h => hxi (by ext; exact h)
            omega
          exact h0 x this hpx'
      have h1' : ∀ x p : Fin k, i ≤ x.val → parent x = some p → dep1 x = dep1 p + 1 := by
        intro x p hx hpx'
        have hxi : x ≠ xi := by intro h; subst h; rw [hpx] at hpx'; cases hpx'
        have hlt := hinc x p hpx'
        have hpi : p ≠ xi := by intro h; subst h; dsimp [xi] at hlt; omega
        simp only [dep1, Function.update_of_ne hxi, Function.update_of_ne hpi]
        have : i + 1 ≤ x.val := by
          have : x.val ≠ i := fun h => hxi (by ext; exact h)
          omega
        exact h1 x p this hpx'
      have hih := ih (by omega) dep1 h0' h1'
      exact ⟨hih.1, hih.2.1, by have := hih.2.2; omega⟩
    | some p =>
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, Comp.emit_val, Comp.emit_cost]
      set dep1 := Function.update dep xi (dep p + 1)
      have h0' : ∀ x : Fin k, i ≤ x.val → parent x = none → dep1 x = 0 := by
        intro x hx hpx'
        have hxi : x ≠ xi := by intro h; subst h; rw [hpx] at hpx'; cases hpx'
        simp only [dep1, Function.update_of_ne hxi]
        have : i + 1 ≤ x.val := by
          have : x.val ≠ i := fun h => hxi (by ext; exact h)
          omega
        exact h0 x this hpx'
      have h1' : ∀ x q : Fin k, i ≤ x.val → parent x = some q → dep1 x = dep1 q + 1 := by
        intro x q hx hpx'
        have hlt := hinc x q hpx'
        have hqi : q ≠ xi := by intro h; subst h; dsimp [xi] at hlt; omega
        by_cases hxi : x = xi
        · subst hxi
          rw [hpx] at hpx'
          injection hpx' with hpq; subst hpq
          simp [dep1, Function.update_of_ne hqi]
        · simp only [dep1, Function.update_of_ne hxi, Function.update_of_ne hqi]
          have : i + 1 ≤ x.val := by
            have : x.val ≠ i := fun h => hxi (by ext; exact h)
            omega
          exact h1 x q this hpx'
      have hih := ih (by omega) dep1 h0' h1'
      exact ⟨hih.1, hih.2.1, by have := hih.2.2; omega⟩

/-- Build a `RootedForest k` from an increasing parent array (`parent x = some p → x < p`). -/
def rootedForestOfIncParent {k : ℕ} (parent : Fin k → Option (Fin k))
    (hinc : ∀ x p, parent x = some p → x.val < p.val) : Comp (RootedForest k) :=
  let depComp := computeDepthDown parent k (le_refl k) (fun _ => 0)
  Comp.bind depComp fun _ =>
    Comp.pure
      { parent := parent
        depth := depComp.val
        depth_root := (computeDepthDown_spec parent hinc k (le_refl k) (fun _ => 0)
          (fun x hx => absurd hx (not_le_of_gt x.isLt))
          (fun x _ hx => absurd hx (not_le_of_gt x.isLt))).1
        depth_parent := (computeDepthDown_spec parent hinc k (le_refl k) (fun _ => 0)
          (fun x hx => absurd hx (not_le_of_gt x.isLt))
          (fun x _ hx => absurd hx (not_le_of_gt x.isLt))).2.1 }

theorem rootedForestOfIncParent_cost_le {k : ℕ} (parent : Fin k → Option (Fin k))
    (hinc : ∀ x p, parent x = some p → x.val < p.val) :
    (rootedForestOfIncParent parent hinc).cost ≤ 4 * k := by
  unfold rootedForestOfIncParent
  simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
  exact (computeDepthDown_spec parent hinc k (le_refl k) (fun _ => 0)
    (fun x hx => absurd hx (not_le_of_gt x.isLt))
    (fun x _ hx => absurd hx (not_le_of_gt x.isLt))).2.2

/-- Invariant of `kruskalLoop` after processing prefix `E_proc` of sorted edges. -/
private structure KruskalInv {t : ℕ} (w : Sym2 (Fin t) → ℝ)
    (E_proc : Finset (Sym2 (Fin t))) (st : KruskalState t) : Prop where
  uf_inv : SLInv E_proc st.uf
  num_add : st.uf.numComps + (st.nextNode - t) = t
  next_ge : t ≤ st.nextNode
  next_le : st.nextNode ≤ 2 * t
  parent_inc : ∀ x p, st.parent x = some p → x.val < p.val ∧ p.val < st.nextNode
  unused_root : ∀ x : Fin (2 * t), st.nextNode ≤ x.val → st.parent x = none
  compRoot_lt : ∀ c, (st.compRoot c).val < st.nextNode
  compRoot_is_root : ∀ c, st.uf.comp c = c → st.parent (st.compRoot c) = none
  compRoot_inj : ∀ c1 c2, st.uf.comp c1 = c1 → st.uf.comp c2 = c2 →
    st.compRoot c1 = st.compRoot c2 → c1 = c2
  leaf_reach_root : ∀ v : Fin t,
    ∃ F : RootedForest (2 * t), F.parent = st.parent ∧
      F.rootOf ⟨v.val, by omega⟩ = st.compRoot (st.uf.comp v)
  merge_bottleneck : ∀ (x y : Fin t) (m : Fin (2 * t)),
    (∀ F : RootedForest (2 * t), F.parent = st.parent →
      F.lca ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = some m) →
    x ≠ y →
    t ≤ m.val ∧ m.val < st.nextNode ∧
    SubReachable (E_proc.filter fun e => w e ≤ st.mergeWeight m) x y ∧
    ¬ SubReachable (E_proc.filter fun e => w e < st.mergeWeight m) x y
  merge_band_mem : ∀ m : Fin (2 * t), t ≤ m.val → m.val < st.nextNode →
    ∃ p : Fin t × Fin t, s(p.1, p.2) ∈ E_proc ∧ w s(p.1, p.2) = st.mergeWeight m
  forest_sub : ∀ p ∈ st.forestRev, s(p.1, p.2) ∈ E_proc
  forest_sorted : st.forestRev.reverse.Pairwise (fun a b => w s(a.1, a.2) ≤ w s(b.1, b.2))
  forest_reach_le : ∀ (W : ℝ) (x y : Fin t),
    SubReachable (E_proc.filter fun e => w e ≤ W) x y ↔
    SubReachable ((st.forestRev.map fun p => s(p.1, p.2)).toFinset.filter fun e => w e ≤ W) x y
  forest_reach_lt : ∀ (W : ℝ) (x y : Fin t),
    SubReachable (E_proc.filter fun e => w e < W) x y ↔
    SubReachable ((st.forestRev.map fun p => s(p.1, p.2)).toFinset.filter fun e => w e < W) x y

/-- Any two `RootedForest` structures with the same `parent` function have identical
`depth`, `ancestorUp`, `ancestorAt`, `rootOf`, `IsAncestor`, `sameComponent`, and `lca`. -/
private theorem rootedForest_eq_of_parent {k : ℕ} (F₁ F₂ : RootedForest k)
    (hp : F₁.parent = F₂.parent) : F₁ = F₂ := by
  cases F₁ with | mk p1 d1 dr1 dp1 =>
  cases F₂ with | mk p2 d2 dr2 dp2 =>
  simp only at hp
  subst hp
  have hd : d1 = d2 := by
    funext x
    -- Strong induction on `d1 x`
    suffices ∀ n (v : Fin k), d1 v = n → d1 v = d2 v from this (d1 x) x rfl
    intro n
    induction n with
    | zero =>
      intro v hv
      cases hpv : p1 v with
      | none => rw [hv, dr2 v hpv]
      | some q => have := dp1 v q hpv; omega
    | succ n ih =>
      intro v hv
      cases hpv : p1 v with
      | none => have := dr1 v hpv; omega
      | some q =>
        have h1 := dp1 v q hpv
        have h2 := dp2 v q hpv
        have hq := ih q (by omega)
        omega
  subst hd; rfl

/-- Updating the parent of two old roots `r1 ≠ r2` to a fresh root `nid` (with `parent nid = none`)
preserves all existing subtree ancestry and sets `lca` of cross-component pairs to `nid`. -/
private theorem rootedForest_merge_spec {k : ℕ}
    (F : RootedForest k) (r1 r2 nid : Fin k)
    (hr1 : F.parent r1 = none) (hr2 : F.parent r2 = none) (hnid : F.parent nid = none)
    (h12 : r1 ≠ r2) (h1n : r1 ≠ nid) (h2n : r2 ≠ nid)
    (hnid_no_child : ∀ x, F.parent x ≠ some nid)
    (F' : RootedForest k)
    (hpar' : F'.parent = Function.update (Function.update F.parent r1 (some nid)) r2 (some nid)) :
    (∀ x, F'.rootOf x = if F.rootOf x = r1 ∨ F.rootOf x = r2 then nid else F.rootOf x) ∧
    (∀ x y, F.rootOf x = F.rootOf y → F'.lca x y = F.lca x y) ∧
    (∀ x y, ((F.rootOf x = r1 ∧ F.rootOf y = r2) ∨ (F.rootOf x = r2 ∧ F.rootOf y = r1)) →
      F'.lca x y = some nid) := by
  -- First, for any vertex `x`, if `F.parent x = some p` then `F'.parent x = some p`.
  have hpar_some : ∀ x p, F.parent x = some p → F'.parent x = some p := by
    intro x p hpx
    have hx1 : x ≠ r1 := by intro h; subst h; rw [hr1] at hpx; cases hpx
    have hx2 : x ≠ r2 := by intro h; subst h; rw [hr2] at hpx; cases hpx
    rw [hpar', Function.update_of_ne hx2, Function.update_of_ne hx1, hpx]
  have hpar_r1 : F'.parent r1 = some nid := by
    rw [hpar', Function.update_of_ne h12, Function.update_self]
  have hpar_r2 : F'.parent r2 = some nid := by
    rw [hpar', Function.update_self]
  have hpar_nid : F'.parent nid = none := by
    rw [hpar', Function.update_of_ne h2n.symm, Function.update_of_ne h1n.symm, hnid]
  -- `F'.ancestorUp x t = F.ancestorUp x t` for all `t ≤ F.depth x`.
  have hancUp : ∀ x t, t ≤ F.depth x → F'.ancestorUp x t = F.ancestorUp x t := by
    intro x t
    induction t generalizing x with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      cases hpx : F.parent x with
      | none => have := F.depth_root x hpx; omega
      | some p =>
        rw [F.ancestorUp_parent hpx, F'.ancestorUp_parent (hpar_some x p hpx)]
        have := F.depth_parent x p hpx
        exact ih p (by omega)
  have hdep' : ∀ x, F'.depth x =
      if F.rootOf x = r1 ∨ F.rootOf x = r2 then F.depth x + 1 else F.depth x := by
    intro x
    suffices ∀ n (v : Fin k), F.depth v = n →
        F'.depth v = if F.rootOf v = r1 ∨ F.rootOf v = r2 then F.depth v + 1 else F.depth v from
      this (F.depth x) x rfl
    intro n
    induction n with
    | zero =>
      intro v hv
      cases hpv : F.parent v with
      | some p => have := F.depth_parent v p hpv; omega
      | none =>
        have hrv : F.rootOf v = v := by simp [RootedForest.rootOf, RootedForest.ancestorAt, hv]
        rw [hrv, hv]
        by_cases hv1 : v = r1
        · rw [hv1]; simp [F'.depth_parent r1 nid hpar_r1, F'.depth_root nid hpar_nid]
        · by_cases hv2 : v = r2
          · rw [hv2]; simp [F'.depth_parent r2 nid hpar_r2, F'.depth_root nid hpar_nid]
          · simp only [hv1, hv2, or_self, ↓reduceIte]
            apply F'.depth_root
            rw [hpar', Function.update_of_ne hv2, Function.update_of_ne hv1, hpv]
    | succ n ih =>
      intro v hv
      cases hpv : F.parent v with
      | none => have := F.depth_root v hpv; omega
      | some p =>
        have hdp := F.depth_parent v p hpv
        have hrv := F.rootOf_parent hpv
        have ihp := ih p (by omega)
        rw [F'.depth_parent v p (hpar_some v p hpv), ihp, hrv, hdp]
        split_ifs <;> omega
  have hroot' : ∀ x, F'.rootOf x = if F.rootOf x = r1 ∨ F.rootOf x = r2 then nid else F.rootOf x := by
    intro x
    have hanc := hancUp x (F.depth x) (le_refl _)
    have hrx : F.ancestorUp x (F.depth x) = F.rootOf x := by
      simp [RootedForest.rootOf, RootedForest.ancestorAt]
    rw [hrx] at hanc
    have hroot_step : F'.rootOf x = F'.rootOf (F.rootOf x) := by
      rw [← hanc, F'.rootOf_ancestorUp]
    rw [hroot_step]
    split_ifs with hr
    · rcases hr with hr | hr
      · rw [hr, F'.rootOf_parent hpar_r1]
        have hd0 := F'.depth_root nid hpar_nid
        simp [RootedForest.rootOf, RootedForest.ancestorAt, hd0]
      · rw [hr, F'.rootOf_parent hpar_r2]
        have hd0 := F'.depth_root nid hpar_nid
        simp [RootedForest.rootOf, RootedForest.ancestorAt, hd0]
    · push Not at hr
      have hp0 : F'.parent (F.rootOf x) = none := by
        rw [hpar', Function.update_of_ne hr.2, Function.update_of_ne hr.1, F.parent_rootOf x]
      have hd0 : F'.depth (F.rootOf x) = 0 := F'.depth_root _ hp0
      unfold RootedForest.rootOf RootedForest.ancestorAt
      rw [show F.ancestorUp x (F.depth x - 0) = F.rootOf x from rfl, hd0]
      rfl
  have hisAnc_iff : ∀ a x, F'.IsAncestor a x ↔
      F.IsAncestor a x ∨ (a = nid ∧ (F.rootOf x = r1 ∨ F.rootOf x = r2)) := by
    intro a x
    rw [F'.isAncestor_iff_ancestorUp, F.isAncestor_iff_ancestorUp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases ht' : t ≤ F.depth x
      · left; exact ⟨t, ht', (hancUp x t ht').symm⟩
      · right
        have hdx := hdep' x
        have hrx : F.rootOf x = r1 ∨ F.rootOf x = r2 := by
          by_contra hnot; simp [hnot] at hdx; omega
        have ht_eq : t = F.depth x + 1 := by simp [hrx] at hdx; omega
        refine ⟨?_, hrx⟩
        rw [ht_eq, ← F'.ancestorUp_add, hancUp x (F.depth x) (le_refl _)]
        have hrx' : F.ancestorUp x (F.depth x) = F.rootOf x := by
          simp [RootedForest.rootOf, RootedForest.ancestorAt]
        rw [hrx']
        rcases hrx with h | h <;> rw [h]
        · simp [RootedForest.ancestorUp, hpar_r1]
        · simp [RootedForest.ancestorUp, hpar_r2]
    · rintro (⟨t, ht, rfl⟩ | ⟨rfl, hrx⟩)
      · refine ⟨t, ?_, hancUp x t ht⟩
        rw [hdep' x]; split_ifs <;> omega
      · refine ⟨F.depth x + 1, by rw [hdep' x]; simp [hrx], ?_⟩
        rw [← F'.ancestorUp_add, hancUp x (F.depth x) (le_refl _)]
        have hrx' : F.ancestorUp x (F.depth x) = F.rootOf x := by
          simp [RootedForest.rootOf, RootedForest.ancestorAt]
        rw [hrx']
        rcases hrx with h | h <;> rw [h]
        · simp [RootedForest.ancestorUp, hpar_r1]
        · simp [RootedForest.ancestorUp, hpar_r2]
  refine ⟨hroot', ?_, ?_⟩
  · intro x y hsame
    cases hl : F.lca x y with
    | none =>
      exact absurd hsame ((F.lca_eq_none_iff x y).mp hl)
    | some w =>
      have hw := F.lca_is_common_ancestor hl
      apply F'.lca_unique
      · exact (hisAnc_iff w x).mpr (Or.inl hw.1)
      · exact (hisAnc_iff w y).mpr (Or.inl hw.2)
      · intro a hax hay
        rcases (hisAnc_iff a x).mp hax with h1 | ⟨ha_eq, _⟩
        · rcases (hisAnc_iff a y).mp hay with h2 | ⟨ha_eq, _⟩
          · have hdw := F.lca_greatest_depth hl a h1 h2
            have hra : F.rootOf a = F.rootOf w := by
              rw [← F.rootOf_eq_of_isAncestor h1, ← F.rootOf_eq_of_isAncestor hw.1]
            rw [hdep' a, hdep' w, hra]
            split_ifs <;> omega
          · rw [ha_eq, F'.depth_root nid hpar_nid]; exact Nat.zero_le _
        · rw [ha_eq, F'.depth_root nid hpar_nid]; exact Nat.zero_le _
  · intro x y hcross
    have hrx : F.rootOf x = r1 ∨ F.rootOf x = r2 := by rcases hcross with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hry : F.rootOf y = r1 ∨ F.rootOf y = r2 := by rcases hcross with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have hdiff : F.rootOf x ≠ F.rootOf y := by
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact h12
      · exact h12.symm
    apply F'.lca_unique
    · exact (hisAnc_iff nid x).mpr (Or.inr ⟨rfl, hrx⟩)
    · exact (hisAnc_iff nid y).mpr (Or.inr ⟨rfl, hry⟩)
    · intro a hax hay
      rcases (hisAnc_iff a x).mp hax with h1 | ⟨rfl, _⟩
      · rcases (hisAnc_iff a y).mp hay with h2 | ⟨rfl, _⟩
        · exfalso; exact hdiff ((F.sameComponent_iff_exists_common x y).mpr ⟨a, h1, h2⟩)
        · exact le_refl _
      · exact le_refl _

private theorem kruskalLoop_spec {t : ℕ} (w : Sym2 (Fin t) → ℝ) :
    ∀ (es : List (ℕ × Fin t × Fin t)) (E_proc : Finset (Sym2 (Fin t))) (st : KruskalState t),
      KruskalInv w E_proc st →
      (∀ e ∈ E_proc, ∀ q ∈ es, w e ≤ w s(q.2.1, q.2.2)) →
      es.Pairwise (fun a b => w s(a.2.1, a.2.2) ≤ w s(b.2.1, b.2.2)) →
      (∀ q ∈ es, q.2.1 ≠ q.2.2) →
      let stf := (kruskalLoop w st es).val
      let E_all := E_proc ∪ (es.map fun q => s(q.2.1, q.2.2)).toFinset
      KruskalInv w E_all stf ∧
      (∀ m : Fin (2 * t), t ≤ m.val → m.val < stf.nextNode →
        (m.val < st.nextNode ∧ stf.mergeBand m = st.mergeBand m ∧ stf.mergeWeight m = st.mergeWeight m) ∨
        ∃ q ∈ es, q.1 = stf.mergeBand m ∧ w s(q.2.1, q.2.2) = stf.mergeWeight m) ∧
      (kruskalLoop w st es).cost + 2 * slPotential stf.uf ≤
        13 * es.length + 2 * slPotential st.uf := by
  intro es
  induction es with
  | nil =>
    intro E_proc st hinv _ _ _
    simp only [kruskalLoop, Comp.pure_val, Comp.pure_cost, List.map_nil, List.toFinset_nil,
      Finset.union_empty, List.length_nil, mul_zero, zero_add]
    exact ⟨hinv, fun m _ hm => Or.inl ⟨hm, trivial, trivial⟩, le_refl _⟩
  | cons q rest ih =>
    rcases q with ⟨b, u, v⟩
    intro E_proc st hinv hle_proc hsort hne_es
    obtain ⟨hq_le_rest, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have huv_ne : u ≠ v := hne_es (b, u, v) (List.mem_cons_self ..)
    have hrest_ne : ∀ r ∈ rest, r.2.1 ≠ r.2.2 := fun r hr => hne_es r (List.mem_cons_of_mem _ hr)
    have hE_eq : E_proc ∪ (((b, u, v) :: rest).map fun r => s(r.2.1, r.2.2)).toFinset =
        insert s(u, v) E_proc ∪ (rest.map fun r => s(r.2.1, r.2.2)).toFinset := by
      ext e; simp [or_left_comm, or_comm]
    have hle_next : ∀ e ∈ insert s(u, v) E_proc, ∀ r ∈ rest, w e ≤ w s(r.2.1, r.2.2) := by
      intro e he r hr
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hq_le_rest r hr
      · exact hle_proc e he' r (List.mem_cons_of_mem _ hr)
    have hu_spec := slUnion_spec hinv.uf_inv u v
    unfold kruskalLoop
    simp only [Comp.bind_val', Comp.bind_cost']
    set res := (slUnion st.uf u v).val
    by_cases hmerged : res.1 = true
    · simp only [hmerged, ↓reduceIte]
      obtain ⟨hpair, hwl_ne, hnum_drop, hcomp'⟩ := hu_spec.2.2.2.1 hmerged
      have hnum_ge : 2 ≤ st.uf.numComps := by
        -- win ≠ lose are two distinct roots of st.uf!
        have hwin_r : st.uf.comp res.2.1 = res.2.1 := by
          rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact hinv.uf_inv.comp_idem _
        have hlose_r : st.uf.comp res.2.2.1 = res.2.2.1 := by
          rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact hinv.uf_inv.comp_idem _
        rw [hinv.uf_inv.numComps_eq]
        have hsub : ({res.2.1, res.2.2.1} : Finset (Fin t)) ⊆
            Finset.univ.filter (fun c : Fin t => st.uf.comp c = c) := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> simp [hwin_r, hlose_r]
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair hwl_ne] at h2
        exact h2
      have hnext_lt : st.nextNode < 2 * t := by
        have := hinv.num_add; have := hinv.next_ge; omega
      simp only [hnext_lt, ↓reduceDIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      set win := res.2.1
      set lose := res.2.2.1
      set uf' := res.2.2.2
      set nid : Fin (2 * t) := ⟨st.nextNode, hnext_lt⟩
      set r1 := st.compRoot win
      set r2 := st.compRoot lose
      set par' := Function.update (Function.update st.parent r1 (some nid)) r2 (some nid)
      set st1 : KruskalState t :=
        { uf := uf'
          compRoot := Function.update st.compRoot win nid
          parent := par'
          mergeWeight := Function.update st.mergeWeight nid (w s(u, v))
          mergeBand := Function.update st.mergeBand nid b
          nextNode := st.nextNode + 1
          forestRev := (u, v) :: st.forestRev }
      have hwin_r : st.uf.comp win = win := by
        rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact hinv.uf_inv.comp_idem _
      have hlose_r : st.uf.comp lose = lose := by
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact hinv.uf_inv.comp_idem _
      have hr1_lt : r1.val < st.nextNode := hinv.compRoot_lt win
      have hr2_lt : r2.val < st.nextNode := hinv.compRoot_lt lose
      have hr1_ne_r2 : r1 ≠ r2 := fun h => hwl_ne (hinv.compRoot_inj win lose hwin_r hlose_r h)
      have hr1_ne_nid : r1 ≠ nid := fun h => by have := congrArg Fin.val h; dsimp [nid] at this; omega
      have hr2_ne_nid : r2 ≠ nid := fun h => by have := congrArg Fin.val h; dsimp [nid] at this; omega
      have hpar_inc1 : ∀ x p, st1.parent x = some p → x.val < p.val ∧ p.val < st1.nextNode := by
        intro x p hpx
        dsimp only [st1, par'] at hpx ⊢
        by_cases hx2 : x = r2
        · subst hx2; simp only [Function.update_self, Option.some.injEq] at hpx; subst hpx
          exact ⟨hr2_lt, by simp [nid]⟩
        · rw [Function.update_of_ne hx2] at hpx
          by_cases hx1 : x = r1
          · subst hx1; simp only [Function.update_self, Option.some.injEq] at hpx; subst hpx
            exact ⟨hr1_lt, by simp [nid]⟩
          · rw [Function.update_of_ne hx1] at hpx
            obtain ⟨h1, h2⟩ := hinv.parent_inc x p hpx
            exact ⟨h1, by omega⟩
      let F0 : RootedForest (2 * t) := (rootedForestOfIncParent st.parent (fun x p h => (hinv.parent_inc x p h).1)).val
      have hF0_par : F0.parent = st.parent := rfl
      let F1 : RootedForest (2 * t) := (rootedForestOfIncParent st1.parent (fun x p h => (hpar_inc1 x p h).1)).val
      have hF1_par : F1.parent = st1.parent := rfl
      have hF_merge := rootedForest_merge_spec F0 r1 r2 nid
        (hinv.compRoot_is_root win hwin_r) (hinv.compRoot_is_root lose hlose_r)
        (hinv.unused_root nid (le_refl _)) hr1_ne_r2 hr1_ne_nid hr2_ne_nid
        (fun x h => by have := (hinv.parent_inc x nid h).2; dsimp [nid] at this; omega)
        F1 rfl
      have hF0_root : ∀ x : Fin t, F0.rootOf ⟨x.val, by omega⟩ = st.compRoot (st.uf.comp x) := by
        intro x
        obtain ⟨Fx, hFx_p, hFx_r⟩ := hinv.leaf_reach_root x
        have heqF : F0 = Fx := rootedForest_eq_of_parent F0 Fx (hF0_par.trans hFx_p.symm)
        rw [heqF]; exact hFx_r
      have hinv1 : KruskalInv w (insert s(u, v) E_proc) st1 := by
        refine ⟨hu_spec.1,
          by have := hinv.num_add; have := hinv.next_ge; dsimp only [st1]; omega,
          by have := hinv.next_ge; dsimp only [st1]; omega,
          by dsimp only [st1]; omega,
          hpar_inc1,
          fun x hx => by
            dsimp only [st1, par'] at hx ⊢
            have hx2 : x ≠ r2 := fun h => by subst h; omega
            have hx1 : x ≠ r1 := fun h => by subst h; omega
            rw [Function.update_of_ne hx2, Function.update_of_ne hx1]
            exact hinv.unused_root x (by omega),
          fun c => by
            dsimp only [st1]
            by_cases hcw : c = win
            · subst hcw; simp [nid]
            · rw [Function.update_of_ne hcw]; have := hinv.compRoot_lt c; omega,
          fun c hc => by
            dsimp only [st1, par'] at hc ⊢
            by_cases hcw : c = win
            · subst hcw; simp only [Function.update_self]
              rw [Function.update_of_ne hr2_ne_nid.symm, Function.update_of_ne hr1_ne_nid.symm]
              exact hinv.unused_root nid (le_refl _)
            · rw [Function.update_of_ne hcw]
              have hcl : c ≠ lose := by
                intro h; subst h; rw [hcomp' lose, if_pos hlose_r] at hc; exact hwl_ne hc
              have hc_old : st.uf.comp c = c := by
                rw [hcomp' c] at hc
                split_ifs at hc with h1
                · exact absurd hc.symm hcw
                · exact hc
              have hne_r1 : st.compRoot c ≠ r1 := fun h => hcw (hinv.compRoot_inj c win hc_old hwin_r h)
              have hne_r2 : st.compRoot c ≠ r2 := fun h => hcl (hinv.compRoot_inj c lose hc_old hlose_r h)
              rw [Function.update_of_ne hne_r2, Function.update_of_ne hne_r1]
              exact hinv.compRoot_is_root c hc_old,
          fun c1 c2 hc1 hc2 heqc => by
            dsimp only [st1] at heqc
            have hne_l1 : c1 ≠ lose := fun h => by subst h; rw [hcomp' lose, if_pos hlose_r] at hc1; exact hwl_ne hc1
            have hne_l2 : c2 ≠ lose := fun h => by subst h; rw [hcomp' lose, if_pos hlose_r] at hc2; exact hwl_ne hc2
            have hc1_old : st.uf.comp c1 = c1 := by
              rw [hcomp' c1] at hc1; split_ifs at hc1 with h1
              · have h1' := congrArg st.uf.comp hc1; rw [hwin_r] at h1'; exact absurd (h1'.trans h1) hwl_ne
              · exact hc1
            have hc2_old : st.uf.comp c2 = c2 := by
              rw [hcomp' c2] at hc2; split_ifs at hc2 with h1
              · have h1' := congrArg st.uf.comp hc2; rw [hwin_r] at h1'; exact absurd (h1'.trans h1) hwl_ne
              · exact hc2
            by_cases h1w : c1 = win <;> by_cases h2w : c2 = win
            · exact h1w.trans h2w.symm
            · rw [h1w, Function.update_self, Function.update_of_ne h2w] at heqc
              have := hinv.compRoot_lt c2; have := congrArg Fin.val heqc; dsimp [nid] at this; omega
            · rw [h2w, Function.update_of_ne h1w, Function.update_self] at heqc
              have := hinv.compRoot_lt c1; have := congrArg Fin.val heqc; dsimp [nid] at this; omega
            · rw [Function.update_of_ne h1w, Function.update_of_ne h2w] at heqc
              exact hinv.compRoot_inj c1 c2 hc1_old hc2_old heqc,
          fun x => ⟨F1, hF1_par, by
            rw [hF_merge.1 ⟨x.val, by omega⟩, hF0_root x]
            dsimp only [st1]
            rw [hcomp' x]
            by_cases hxl : st.uf.comp x = lose
            · simp [hxl, r2]
            · by_cases hxw : st.uf.comp x = win
              · simp [hxl, hxw, r1]
              · have hne1 : st.compRoot (st.uf.comp x) ≠ r1 :=
                  fun h => hxw (hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem x) hwin_r h)
                have hne2 : st.compRoot (st.uf.comp x) ≠ r2 :=
                  fun h => hxl (hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem x) hlose_r h)
                simp [hxl, hxw, hne1, hne2]⟩,
          fun x y m hlca hxy => ?_,
          fun m hm1 hm2 => ?_,
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hinv.forest_sub p hp'),
          by
            dsimp only [st1]
            rw [List.reverse_cons, List.pairwise_append]
            refine ⟨hinv.forest_sorted, List.pairwise_singleton _ _, fun a ha b' hb' => ?_⟩
            simp only [List.mem_singleton] at hb'; subst hb'
            exact hle_proc s(a.1, a.2) (hinv.forest_sub a (List.mem_reverse.mp ha)) (b, u, v) (List.mem_cons_self ..),
          fun W x y => ?_,
          fun W x y => ?_⟩
        · -- merge_bottleneck
          have hlca1 := hlca F1 hF1_par
          by_cases hsame0 : st.uf.comp x = st.uf.comp y
          · have hroot_eq : F0.rootOf ⟨x.val, by omega⟩ = F0.rootOf ⟨y.val, by omega⟩ := by
              rw [hF0_root x, hF0_root y, hsame0]
            rw [hF_merge.2.1 _ _ hroot_eq] at hlca1
            have hlca0 : ∀ F : RootedForest (2 * t), F.parent = st.parent →
                F.lca ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = some m := by
              intro F hFp
              rw [rootedForest_eq_of_parent F F0 (hFp.trans hF0_par.symm)]; exact hlca1
            obtain ⟨hm1, hm2, hreach_le, hnot_lt⟩ := hinv.merge_bottleneck x y m hlca0 hxy
            have hm_ne_nid : m ≠ nid := fun h => by subst h; dsimp [nid] at hm2; omega
            have hmw : st1.mergeWeight m = st.mergeWeight m := by
              dsimp only [st1]; exact Function.update_of_ne hm_ne_nid _ _
            refine ⟨hm1, by dsimp [st1]; omega, ?_, ?_⟩
            · rw [hmw]
              obtain ⟨p⟩ := hreach_le
              exact ⟨p.lift (Finset.filter_subset_filter _ (Finset.subset_insert _ _))⟩
            · rw [hmw]
              -- Since every e ∈ E_proc has w e ≤ w s(u, v) and st.mergeWeight m comes from E_proc,
              -- s(u, v) cannot have weight < st.mergeWeight m!
              obtain ⟨p0, hp0E, hp0w⟩ := hinv.merge_band_mem m hm1 hm2
              have hle_uv : st.mergeWeight m ≤ w s(u, v) := by
                rw [← hp0w]; exact hle_proc _ hp0E (b, u, v) (List.mem_cons_self ..)
              have hfilt_eq : (insert s(u, v) E_proc).filter (fun e => w e < st.mergeWeight m) =
                  E_proc.filter (fun e => w e < st.mergeWeight m) := by
                ext e; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | he, hlt⟩
                  · linarith
                  · exact ⟨he, hlt⟩
                · rintro ⟨he, hlt⟩; exact ⟨Or.inr he, hlt⟩
              rw [hfilt_eq]; exact hnot_lt
          · -- Different components before this step; since lca exists in F1, they must be the two merged ones!
            have hsame1 : F1.sameComponent ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
              by_contra hns; rw [(F1.lca_eq_none_iff _ _).mpr hns] at hlca1; cases hlca1
            have hcross : (F0.rootOf ⟨x.val, by omega⟩ = r1 ∧ F0.rootOf ⟨y.val, by omega⟩ = r2) ∨
                (F0.rootOf ⟨x.val, by omega⟩ = r2 ∧ F0.rootOf ⟨y.val, by omega⟩ = r1) := by
              unfold RootedForest.sameComponent at hsame1
              rw [hF_merge.1, hF_merge.1, hF0_root x, hF0_root y] at hsame1
              have hne_r : st.compRoot (st.uf.comp x) ≠ st.compRoot (st.uf.comp y) :=
                fun h => hsame0 (hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem x) (hinv.uf_inv.comp_idem y) h)
              rw [hF0_root x, hF0_root y]
              split_ifs at hsame1 with hx hy hy
              · rcases hx with hx | hx <;> rcases hy with hy | hy
                · exact absurd (hx.trans hy.symm) hne_r
                · exact Or.inl ⟨hx, hy⟩
                · exact Or.inr ⟨hx, hy⟩
                · exact absurd (hx.trans hy.symm) hne_r
              · exfalso; have := hinv.compRoot_lt (st.uf.comp y)
                have := congrArg Fin.val hsame1; dsimp [nid] at this; omega
              · exfalso; have := hinv.compRoot_lt (st.uf.comp x)
                have := congrArg Fin.val hsame1; dsimp [nid] at this; omega
              · exact absurd hsame1 hne_r
            rw [hF_merge.2.2 _ _ hcross] at hlca1
            injection hlca1 with hm_eq; subst hm_eq
            have hmw : st1.mergeWeight nid = w s(u, v) := by simp [st1]
            refine ⟨by dsimp [nid]; exact hinv.next_ge, by dsimp [st1, nid]; omega, ?_, ?_⟩
            · rw [hmw]
              have hall : (insert s(u, v) E_proc).filter (fun e => w e ≤ w s(u, v)) = insert s(u, v) E_proc := by
                rw [Finset.filter_eq_self]
                intro e he; rcases Finset.mem_insert.mp he with rfl | he'
                · exact le_refl _
                · exact hle_proc e he' (b, u, v) (List.mem_cons_self ..)
              rw [hall, ← hu_spec.1.equiv_reach]
              rw [hF0_root x, hF0_root y] at hcross
              have hcomp_xy : (st.uf.comp x = win ∧ st.uf.comp y = lose) ∨
                  (st.uf.comp x = lose ∧ st.uf.comp y = win) := by
                rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem x) hwin_r h1,
                    hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem y) hlose_r h2⟩
                · exact Or.inr ⟨hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem x) hlose_r h1,
                    hinv.compRoot_inj _ _ (hinv.uf_inv.comp_idem y) hwin_r h2⟩
              rw [hcomp' x, hcomp' y]
              rcases hcomp_xy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy, hwl_ne]
            · rw [hmw]
              intro hreach_lt
              have hsub : (insert s(u, v) E_proc).filter (fun e => w e < w s(u, v)) ⊆ E_proc := by
                intro e he
                obtain ⟨he1, hlt⟩ := Finset.mem_filter.mp he
                rcases Finset.mem_insert.mp he1 with rfl | he'
                · exact absurd hlt (lt_irrefl _)
                · exact he'
              obtain ⟨p⟩ := hreach_lt
              exact hsame0 ((hinv.uf_inv.equiv_reach x y).mpr ⟨p.lift hsub⟩)
        · -- merge_band_mem
          by_cases hm_eq : m = nid
          · subst hm_eq
            exact ⟨(u, v), Finset.mem_insert_self _ _, by simp [st1]⟩
          · have hm_lt : m.val < st.nextNode := by
              have : m.val ≠ st.nextNode := fun h => hm_eq (by ext; exact h)
              dsimp [st1] at hm2; omega
            obtain ⟨p0, hp0E, hp0w⟩ := hinv.merge_band_mem m hm1 hm_lt
            exact ⟨p0, Finset.mem_insert_of_mem hp0E, by dsimp [st1]; rw [Function.update_of_ne hm_eq]; exact hp0w⟩
        · -- forest_reach_le
          dsimp only [st1]
          simp only [List.map_cons, List.toFinset_cons]
          by_cases hW : w s(u, v) ≤ W
          · rw [Finset.filter_insert, if_pos hW, Finset.filter_insert, if_pos hW]
            rw [subReachable_insert_iff, subReachable_insert_iff]
            simp only [hinv.forest_reach_le W]
          · rw [Finset.filter_insert, if_neg hW, Finset.filter_insert, if_neg hW]
            exact hinv.forest_reach_le W x y
        · -- forest_reach_lt
          dsimp only [st1]
          simp only [List.map_cons, List.toFinset_cons]
          by_cases hW : w s(u, v) < W
          · rw [Finset.filter_insert, if_pos hW, Finset.filter_insert, if_pos hW]
            rw [subReachable_insert_iff, subReachable_insert_iff]
            simp only [hinv.forest_reach_lt W]
          · rw [Finset.filter_insert, if_neg hW, Finset.filter_insert, if_neg hW]
            exact hinv.forest_reach_lt W x y
      have hih := ih (insert s(u, v) E_proc) st1 hinv1 hle_next hrest_sort hrest_ne
      rw [hE_eq]
      refine ⟨hih.1, ?_, ?_⟩
      · intro m hm1 hm2
        rcases hih.2.1 m hm1 hm2 with ⟨hmlt, hmb, hmw⟩ | ⟨r, hr, hrb, hrw⟩
        · by_cases hm_eq : m = nid
          · subst hm_eq
            right
            refine ⟨(b, u, v), List.mem_cons_self .., ?_, ?_⟩
            · rw [hmb]; dsimp [st1]; simp
            · rw [hmw]; dsimp [st1]; simp
          · left
            have hm_old : m.val < st.nextNode := by
              have : m.val ≠ st.nextNode := fun h => hm_eq (by ext; exact h)
              dsimp [st1] at hmlt; omega
            refine ⟨hm_old, ?_, ?_⟩
            · rw [hmb]; dsimp [st1]; exact Function.update_of_ne hm_eq _ _
            · rw [hmw]; dsimp [st1]; exact Function.update_of_ne hm_eq _ _
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hrb, hrw⟩
      · have hc1 : (slUnion st.uf u v).cost + 2 * slPotential uf' ≤ 7 + 2 * slPotential st.uf := hu_spec.2.2.2.2
        have hc2 : (kruskalLoop w st1 rest).cost + 2 * slPotential (kruskalLoop w st1 rest).val.uf ≤
            13 * rest.length + 2 * slPotential uf' := hih.2.2
        simp only [List.length_cons]
        omega
    · have hnot_merged : res.1 = false := Bool.eq_false_iff.mpr hmerged
      simp only [hnot_merged, Bool.false_eq_true, ↓reduceIte]
      have huf_eq : res.2.2.2 = st.uf := hu_spec.2.2.1 hnot_merged
      have hcomp_uv : st.uf.comp u = st.uf.comp v := by
        by_contra hne; exact hmerged (hu_spec.2.1.mpr hne)
      have hreach_uv : SubReachable E_proc u v := (hinv.uf_inv.equiv_reach u v).mp hcomp_uv
      have hall_le_uv : ∀ e ∈ E_proc, w e ≤ w s(u, v) :=
        fun e he => hle_proc e he (b, u, v) (List.mem_cons_self ..)
      have hinv1 : KruskalInv w (insert s(u, v) E_proc) st := by
        refine ⟨huf_eq ▸ hu_spec.1, hinv.num_add, hinv.next_ge, hinv.next_le, hinv.parent_inc,
          hinv.unused_root, hinv.compRoot_lt, hinv.compRoot_is_root, hinv.compRoot_inj,
          hinv.leaf_reach_root, ?_, ?_, fun p hp => Finset.mem_insert_of_mem (hinv.forest_sub p hp),
          hinv.forest_sorted, ?_, ?_⟩
        · intro x y m hlca hxy
          obtain ⟨hm1, hm2, hr1, hr2⟩ := hinv.merge_bottleneck x y m hlca hxy
          refine ⟨hm1, hm2, ?_, ?_⟩
          · obtain ⟨p⟩ := hr1
            exact ⟨p.lift (Finset.filter_subset_filter _ (Finset.subset_insert _ _))⟩
          · obtain ⟨p0, hp0E, hp0w⟩ := hinv.merge_band_mem m hm1 hm2
            have hle_mw : st.mergeWeight m ≤ w s(u, v) := hp0w ▸ hall_le_uv _ hp0E
            have hfeq : (insert s(u, v) E_proc).filter (fun e => w e < st.mergeWeight m) =
                E_proc.filter (fun e => w e < st.mergeWeight m) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | he, hlt⟩
                · linarith
                · exact ⟨he, hlt⟩
              · rintro ⟨he, hlt⟩; exact ⟨Or.inr he, hlt⟩
            rw [hfeq]; exact hr2
        · intro m hm1 hm2
          obtain ⟨p0, hp0E, hp0w⟩ := hinv.merge_band_mem m hm1 hm2
          exact ⟨p0, Finset.mem_insert_of_mem hp0E, hp0w⟩
        · intro W x y
          rw [← hinv.forest_reach_le W x y]
          by_cases hW : w s(u, v) ≤ W
          · rw [Finset.filter_insert, if_pos hW, subReachable_insert_iff]
            have hE_all : E_proc.filter (fun e => w e ≤ W) = E_proc := by
              rw [Finset.filter_eq_self]; intro e he; exact le_trans (hall_le_uv e he) hW
            rw [hE_all]
            constructor
            · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact h
              · exact subReachable_trans (subReachable_trans h1 hreach_uv) h2
              · exact subReachable_trans (subReachable_trans h1 (subReachable_symm hreach_uv)) h2
            · exact Or.inl
          · rw [Finset.filter_insert, if_neg hW]
        · intro W x y
          rw [← hinv.forest_reach_lt W x y]
          by_cases hW : w s(u, v) < W
          · rw [Finset.filter_insert, if_pos hW, subReachable_insert_iff]
            have hE_all : E_proc.filter (fun e => w e < W) = E_proc := by
              rw [Finset.filter_eq_self]; intro e he; exact lt_of_le_of_lt (hall_le_uv e he) hW
            rw [hE_all]
            constructor
            · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact h
              · exact subReachable_trans (subReachable_trans h1 hreach_uv) h2
              · exact subReachable_trans (subReachable_trans h1 (subReachable_symm hreach_uv)) h2
            · exact Or.inl
          · rw [Finset.filter_insert, if_neg hW]
      have hih := ih (insert s(u, v) E_proc) st hinv1 hle_next hrest_sort hrest_ne
      rw [hE_eq]
      refine ⟨hih.1, ?_, ?_⟩
      · intro m hm1 hm2
        rcases hih.2.1 m hm1 hm2 with h | ⟨r, hr, hrb, hrw⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hrb, hrw⟩
      · have hc1 := hu_spec.2.2.2.2
        rw [huf_eq] at hc1
        have hc2 := hih.2.2
        simp only [List.length_cons]
        omega

/-- Output of the Kruskal merge forest build on `S`. -/
structure MergeForestData (t : ℕ) where
  forest : RootedForest (2 * t)
  mergeWeight : Fin (2 * t) → ℝ
  mergeBand : Fin (2 * t) → ℕ
  nextNode : ℕ
  forestEdges : List (Fin t × Fin t)

private theorem kruskalInit_inv {t : ℕ} (w : Sym2 (Fin t) → ℝ) :
    KruskalInv w ∅ (kruskalInit t) := by
  let F0 : RootedForest (2 * t) :=
    (rootedForestOfIncParent (fun _ => none) (fun _ _ h => by cases h)).val
  have hF0_dep : ∀ z : Fin (2 * t), F0.depth z = 0 := fun z => F0.depth_root z rfl
  refine ⟨slInit_inv t, by simp [kruskalInit, slInit], le_refl t, by dsimp [kruskalInit]; omega,
    fun _ _ h => by simp [kruskalInit] at h, fun _ _ => rfl,
    fun c => by simp [kruskalInit],
    fun _ _ => rfl, fun c1 c2 _ _ h => by
      have := congrArg Fin.val h; simp [kruskalInit] at this; ext; exact this,
    fun v => ⟨F0, rfl, by
      unfold RootedForest.rootOf RootedForest.ancestorAt
      rw [hF0_dep ⟨v.val, by omega⟩]; rfl⟩,
    fun x y m hlca hxy => by
      have h1 := hlca F0 rfl
      have hns : ¬ F0.sameComponent ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
        unfold RootedForest.sameComponent RootedForest.rootOf RootedForest.ancestorAt
        rw [hF0_dep ⟨x.val, by omega⟩, hF0_dep ⟨y.val, by omega⟩]
        simp only [Nat.sub_zero, RootedForest.ancestorUp_zero]
        intro h; apply hxy; ext; exact congrArg (fun z : Fin (2 * t) => z.val) h
      rw [(F0.lca_eq_none_iff _ _).mpr hns] at h1
      exact absurd h1 (by simp),
    fun m hm1 hm2 => by dsimp [kruskalInit] at hm2; omega,
    by simp [kruskalInit], by simp [kruskalInit],
    fun _ _ _ => by simp [kruskalInit],
    fun _ _ _ => by simp [kruskalInit]⟩

/-- Build the Kruskal merge forest on `2 * t` nodes from sorted band-assigned edges. -/
noncomputable def buildMergeForest {t : ℕ} (S : SampleGraph t)
    (assigned : List (ℕ × Fin t × Fin t))
    (hperm : (assigned.map Prod.snd).Perm S.edgeList)
    (hsort : assigned.Pairwise (fun a b => S.w s(a.2.1, a.2.2) ≤ S.w s(b.2.1, b.2.2))) :
    Comp (MergeForestData t) :=
  let krComp := kruskalLoop S.w (kruskalInit t) assigned
  let stf := krComp.val
  have hloop := kruskalLoop_spec S.w assigned ∅ (kruskalInit t) (kruskalInit_inv S.w) (by simp) hsort
    (fun q hq => S.edgeList_ne (hperm.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  Comp.bind (Comp.emitN .arrayWrite (4 * t) ()) fun _ =>
  Comp.bind krComp fun _ =>
  Comp.bind (rootedForestOfIncParent stf.parent (fun x p h => (hloop.1.parent_inc x p h).1)) fun F =>
  Comp.bind (Comp.emitN .arrayRead stf.forestRev.length stf.forestRev.reverse) fun fEdges =>
    Comp.pure ⟨F, stf.mergeWeight, stf.mergeBand, stf.nextNode, fEdges⟩

theorem buildMergeForest_spec {t : ℕ} (S : SampleGraph t)
    (assigned : List (ℕ × Fin t × Fin t))
    (hperm : (assigned.map Prod.snd).Perm S.edgeList)
    (hsort : assigned.Pairwise (fun a b => S.w s(a.2.1, a.2.2) ≤ S.w s(b.2.1, b.2.2))) :
    let res := (buildMergeForest S assigned hperm hsort).val
    (∀ x y : Fin t, res.forest.sameComponent ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ↔
      SubReachable S.E x y) ∧
    (∀ (x y : Fin t) (m : Fin (2 * t)),
      x ≠ y → res.forest.lca ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = some m →
      t ≤ m.val ∧ m.val < res.nextNode ∧
      SubReachable (S.E.filter fun e => S.w e ≤ res.mergeWeight m) x y ∧
      ¬ SubReachable (S.E.filter fun e => S.w e < res.mergeWeight m) x y ∧
      ∃ q ∈ assigned, q.1 = res.mergeBand m ∧ S.w s(q.2.1, q.2.2) = res.mergeWeight m) ∧
    (∀ p ∈ res.forestEdges, s(p.1, p.2) ∈ S.E) ∧
    res.forestEdges.Pairwise (fun a b => S.w s(a.1, a.2) ≤ S.w s(b.1, b.2)) ∧
    res.forestEdges.length ≤ t ∧
    (∀ (W : ℝ) (x y : Fin t),
      SubReachable (S.E.filter fun e => S.w e < W) x y ↔
      SubReachable ((res.forestEdges.map fun p => s(p.1, p.2)).toFinset.filter fun e => S.w e < W) x y) ∧
    (buildMergeForest S assigned hperm hsort).cost ≤
      14 * S.E.card + 13 * t + 2 * t * Nat.clog 2 (t + 1) := by
  have hE_eq : (∅ : Finset (Sym2 (Fin t))) ∪ (assigned.map fun q => s(q.2.1, q.2.2)).toFinset = S.E := by
    ext e
    simp only [Finset.empty_union, List.mem_toFinset, List.mem_map, S.mem_E_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hperm.subset (List.mem_map.mpr ⟨q, hq, rfl⟩), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hperm.symm.subset hp)
      exact ⟨q, hq, rfl⟩
  have hloop := kruskalLoop_spec S.w assigned ∅ (kruskalInit t) (kruskalInit_inv S.w) (by simp) hsort
    (fun q hq => S.edgeList_ne (hperm.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  set stf := (kruskalLoop S.w (kruskalInit t) assigned).val
  have hinvf : KruskalInv S.w S.E stf := hE_eq ▸ hloop.1
  let F : RootedForest (2 * t) :=
    (rootedForestOfIncParent stf.parent (fun x p h => (hinvf.parent_inc x p h).1)).val
  have hF_par : F.parent = stf.parent := rfl
  have hroot_eq : ∀ x : Fin t, F.rootOf ⟨x.val, by omega⟩ = stf.compRoot (stf.uf.comp x) := by
    intro x
    obtain ⟨Fx, hFx_p, hFx_r⟩ := hinvf.leaf_reach_root x
    rw [rootedForest_eq_of_parent F Fx (hF_par.trans hFx_p.symm)]
    exact hFx_r
  have hlen_ass : assigned.length = S.E.card := by
    have := hperm.length_eq; rw [List.length_map, S.edgeList_length] at this; exact this
  have hflen_le : stf.forestRev.length ≤ t := by
    -- Actually, each merge increments nextNode and pushes to forestRev; let's bound via `forestRev.length ≤ assigned.length`?
    -- Wait: let's prove `stf.forestRev.length = stf.nextNode - t` by quick check!
    suffices ∀ (es : List (ℕ × Fin t × Fin t)) (st : KruskalState t),
        st.forestRev.length + t = st.nextNode →
        (kruskalLoop S.w st es).val.forestRev.length + t = (kruskalLoop S.w st es).val.nextNode by
      have h1 := this assigned (kruskalInit t) (by simp [kruskalInit])
      have h2 := hinvf.next_le
      change stf.forestRev.length + t = stf.nextNode at h1
      omega
    intro es
    induction es with
    | nil => intro st h; exact h
    | cons q rest ihr =>
      intro st h
      rcases q with ⟨b, u, v⟩
      unfold kruskalLoop
      simp only [Comp.bind_val']
      split_ifs
      · exact ihr _ (by simp; omega)
      · exact ihr _ h
      · exact ihr _ h
  unfold buildMergeForest
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, Comp.pure_val, Comp.pure_cost]
  refine ⟨fun x y => ?_, fun x y m hxy hlca => ?_,
    fun p hp => hinvf.forest_sub p (List.mem_reverse.mp hp),
    hinvf.forest_sorted,
    by rw [List.length_reverse]; exact hflen_le,
    fun W x y => ?_,
    ?_⟩
  · unfold RootedForest.sameComponent
    rw [hroot_eq x, hroot_eq y, ← hinvf.uf_inv.equiv_reach x y]
    constructor
    · exact hinvf.compRoot_inj _ _ (hinvf.uf_inv.comp_idem x) (hinvf.uf_inv.comp_idem y)
    · intro h; rw [h]
  · have hlca_all : ∀ F' : RootedForest (2 * t), F'.parent = stf.parent →
        F'.lca ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = some m := by
      intro F' hFp; rw [rootedForest_eq_of_parent F' F (hFp.trans hF_par.symm)]; exact hlca
    obtain ⟨hm1, hm2, hr1, hr2⟩ := hinvf.merge_bottleneck x y m hlca_all hxy
    refine ⟨hm1, hm2, hr1, hr2, ?_⟩
    rcases hloop.2.1 m hm1 hm2 with ⟨hmlt, _, _⟩ | ⟨q, hq, hqb, hqw⟩
    · dsimp [kruskalInit] at hmlt; omega
    · exact ⟨q, hq, hqb, hqw⟩
  · have hset_eq : (stf.forestRev.reverse.map fun p => s(p.1, p.2)).toFinset =
        (stf.forestRev.map fun p => s(p.1, p.2)).toFinset := by
      ext e; simp
    rw [hset_eq]
    exact hinvf.forest_reach_lt W x y
  · have hc_loop : (kruskalLoop S.w (kruskalInit t) assigned).cost + 2 * slPotential stf.uf ≤
        13 * assigned.length + 2 * slPotential (kruskalInit t).uf := hloop.2.2
    have hc_rf := rootedForestOfIncParent_cost_le stf.parent (fun x p h => (hinvf.parent_inc x p h).1)
    have hpot0 := slPotential_le (kruskalInit t).uf
    have hmul : 2 * t * Nat.clog 2 (t + 1) = 2 * (t * Nat.clog 2 (t + 1)) := by ring
    change 4 * t + ((kruskalLoop S.w (kruskalInit t) assigned).cost +
      ((rootedForestOfIncParent stf.parent _).cost + (stf.forestRev.length + 0))) ≤ _
    omega

/-! ### 4.4 Quotient Graph `Q_a` and Lemma 6.4 (`lem:quotlift`) -/

/-- The contracted quotient graph `Q_a` for a sample graph `S` at band anchor `a > 0`:
contracts edges `< a / T^2` and retains edges in `[a / T^2, T^2 * a]` with distinct
contracted endpoints, storing only vertices incident to a retained edge. -/
structure QuotientData {t : ℕ} (S : SampleGraph t) (a : ℝ) where
  Q : Multigraph
  v_le_t : Q.n ≤ t
  v_le_two_m : Q.n ≤ 2 * Q.m
  compMap : Fin t → Option (Fin Q.n)
  compMap_congr : ∀ x y : Fin t,
    SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y →
    compMap x = compMap y
  compMap_eq_iff : ∀ (x y : Fin t) (x' y' : Fin Q.n),
    compMap x = some x' → compMap y = some y' →
    (x' = y' ↔ SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y)
  edge_of_sample : ∀ (u v : Fin t),
    s(u, v) ∈ S.E →
    a / (TParam t : ℝ) ^ 2 ≤ S.w s(u, v) →
    S.w s(u, v) ≤ (TParam t : ℝ) ^ 2 * a →
    ¬ SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) u v →
    ∃ (u' v' : Fin Q.n) (e : Fin Q.m),
      compMap u = some u' ∧ compMap v = some v' ∧ Q.EdgeStep u' v' e ∧ Q.w e = S.w s(u, v)
  sample_of_edge : ∀ (e : Fin Q.m),
    ∃ (u v : Fin t),
      s(u, v) ∈ S.E ∧
      a / (TParam t : ℝ) ^ 2 ≤ S.w s(u, v) ∧
      S.w s(u, v) ≤ (TParam t : ℝ) ^ 2 * a ∧
      compMap u = some (Q.u e) ∧ compMap v = some (Q.v e) ∧ Q.w e = S.w s(u, v)
  m_le_window : Q.m ≤ (S.E.filter fun e =>
    a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a).card

/-- Project a sample walk using only edges `≤ T^2 * a` to a quotient walk in `Q_a`. -/
private theorem project_walk_to_quotient {t : ℕ} {S : SampleGraph t} {a : ℝ}
    (qd : QuotientData S a) :
    ∀ {x y : Fin t} (p : SubWalk S.E x y),
      (∀ e ∈ p.edgeList, S.w e ≤ (TParam t : ℝ) ^ 2 * a) →
      ¬ SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y →
      ∃ (x' y' : Fin qd.Q.n) (q : qd.Q.Walk x' y'),
        qd.compMap x = some x' ∧ qd.compMap y = some y' ∧ q.len ≤ p.len S.w := by
  set Elight := S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2
  suffices hstrong : ∀ {x y : Fin t} (p : SubWalk S.E x y),
      (∀ e ∈ p.edgeList, S.w e ≤ (TParam t : ℝ) ^ 2 * a) →
      SubReachable Elight x y ∨
      ∃ (x' y' : Fin qd.Q.n) (q : qd.Q.Walk x' y'),
        qd.compMap x = some x' ∧ qd.compMap y = some y' ∧ q.len ≤ p.len S.w by
    intro x y p hle hnr
    exact (hstrong p hle).resolve_left hnr
  intro x y p
  induction p with
  | nil z => intro _; exact Or.inl (subReachable_refl Elight z)
  | @cons x z y hxz rest ih =>
    intro hle
    have hxz_le : S.w s(x, z) ≤ (TParam t : ℝ) ^ 2 * a := hle _ (by simp [SubWalk.edgeList])
    have hrest_le : ∀ e ∈ rest.edgeList, S.w e ≤ (TParam t : ℝ) ^ 2 * a :=
      fun e he => hle e (List.mem_cons_of_mem _ he)
    have hw_nn : 0 ≤ S.w s(x, z) := S.w_nonneg hxz
    have hrest_nn : 0 ≤ rest.len S.w := rest.len_nonneg (fun _ he => S.w_nonneg he)
    by_cases hstep_light : SubReachable Elight x z
    · rcases ih hrest_le with hrest_light | ⟨z', y', q, hcz, hcy, hqlen⟩
      · exact Or.inl (subReachable_trans hstep_light hrest_light)
      · right
        refine ⟨z', y', q, ?_, hcy, ?_⟩
        · rw [qd.compMap_congr x z hstep_light]; exact hcz
        · simp only [SubWalk.len]; linarith
    · have hxz_ge : a / (TParam t : ℝ) ^ 2 ≤ S.w s(x, z) := by
        by_contra hlt; push Not at hlt
        exact hstep_light ⟨.cons (Finset.mem_filter.mpr ⟨hxz, hlt⟩) (.nil z)⟩
      obtain ⟨x', z', e, hcx, hcz, hstep_q, hwe⟩ :=
        qd.edge_of_sample x z hxz hxz_ge hxz_le hstep_light
      rcases ih hrest_le with hrest_light | ⟨z'', y', q, hcz'', hcy, hqlen⟩
      · right
        refine ⟨x', z', .cons e hstep_q (.nil z'), hcx, ?_, ?_⟩
        · rw [← qd.compMap_congr z y hrest_light]; exact hcz
        · simp only [Multigraph.Walk.len, SubWalk.len, hwe]; linarith
      · have hzeq : z' = z'' := Option.some.inj (hcz.symm.trans hcz'')
        subst hzeq
        right
        refine ⟨x', y', .cons e hstep_q q, hcx, hcy, ?_⟩
        simp only [Multigraph.Walk.len, SubWalk.len, hwe]
        linarith

/-- Lift a quotient walk in `Q_a` back to a sample walk in `S`, using at most `t` light
detour edges per visited quotient vertex (`≤ (q.edges + 1) * t * (a / T^2)` added length). -/
private theorem lift_quotient_walk {t : ℕ} {S : SampleGraph t} {a : ℝ} (ha : 0 < a)
    (qd : QuotientData S a) :
    ∀ {x' y' : Fin qd.Q.n} (q : qd.Q.Walk x' y') (x y : Fin t),
      qd.compMap x = some x' → qd.compMap y = some y' →
      ∃ p : SubWalk S.E x y,
        p.len S.w ≤ q.len + (((q.edges + 1) * t : ℕ) : ℝ) * (a / (TParam t : ℝ) ^ 2) ∧
        (∀ e ∈ p.edgeList, S.w e < a / (TParam t : ℝ) ^ 2 ∨ S.w e ≤ q.maxEdge) := by
  set Elight := S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2
  have hlight_sub : Elight ⊆ S.E := Finset.filter_subset _ _
  have hlift_mem : ∀ {u v : Fin t} (w : SubWalk Elight u v) (e : Sym2 (Fin t)),
      e ∈ (w.lift hlight_sub).edgeList → e ∈ w.edgeList := by
    intro u v w e
    induction w with
    | nil _ => intro h; exact h
    | cons _ _ ihw =>
      intro h; simp only [SubWalk.lift, SubWalk.edgeList, List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (ihw h')
  have hdetour : ∀ u v : Fin t, SubReachable Elight u v →
      ∃ d : SubWalk S.E u v,
        d.len S.w ≤ (t : ℝ) * (a / (TParam t : ℝ) ^ 2) ∧
        ∀ e ∈ d.edgeList, S.w e < a / (TParam t : ℝ) ^ 2 := by
    intro u v hreach
    obtain ⟨w0⟩ := hreach
    let ⟨w1, hnodup, _, _⟩ := w0.toPath
    have hedges : w1.edges < t := w1.nodup_edges_lt hnodup
    have hlt_all : ∀ e ∈ w1.edgeList, S.w e < a / (TParam t : ℝ) ^ 2 :=
      fun e he => (Finset.mem_filter.mp (w1.edgeList_mem_E he)).2
    have hle_all : ∀ e ∈ w1.edgeList, S.w e ≤ a / (TParam t : ℝ) ^ 2 :=
      fun e he => le_of_lt (hlt_all e he)
    have hlen : w1.len S.w ≤ (w1.edges : ℝ) * (a / (TParam t : ℝ) ^ 2) :=
      w1.len_le_edges_mul hle_all
    have hlen_t : (w1.edges : ℝ) * (a / (TParam t : ℝ) ^ 2) ≤ (t : ℝ) * (a / (TParam t : ℝ) ^ 2) := by
      have hpos_r : 0 ≤ a / (TParam t : ℝ) ^ 2 := by positivity
      have hle_t : (w1.edges : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt hedges
      exact mul_le_mul_of_nonneg_right hle_t hpos_r
    refine ⟨w1.lift hlight_sub, ?_, fun e he => hlt_all e (hlift_mem w1 e he)⟩
    rw [w1.len_lift hlight_sub S.w]; exact hlen.trans hlen_t
  have hmem_append : ∀ {u1 u2 u3 : Fin t} (w1 : SubWalk S.E u1 u2) (w2 : SubWalk S.E u2 u3)
      (ed : Sym2 (Fin t)), ed ∈ (w1.append w2).edgeList → ed ∈ w1.edgeList ∨ ed ∈ w2.edgeList := by
    intro u1 u2 u3 w1
    induction w1 with
    | nil _ => intro _ _ h; exact Or.inr h
    | cons _ _ ihw =>
      intro w2 ed h; simp only [SubWalk.append, SubWalk.edgeList, List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl (Or.inl rfl)
      · rcases ihw w2 ed h' with hl | hr
        · exact Or.inl (Or.inr hl)
        · exact Or.inr hr
  intro x' y' q
  induction q with
  | nil z' =>
    intro x y hcx hcy
    have hreach : SubReachable Elight x y := (qd.compMap_eq_iff x y z' z' hcx hcy).mp rfl
    obtain ⟨d, hdlen, hdlt⟩ := hdetour x y hreach
    refine ⟨d, ?_, fun e he => Or.inl (hdlt e he)⟩
    simp only [Multigraph.Walk.len, Multigraph.Walk.edges, Nat.zero_add, Nat.one_mul, zero_add]
    exact hdlen
  | @cons x' z' y' e hstep rest ih =>
    intro x y hcx hcy
    obtain ⟨u0, v0, huvE, _, _, hcu0, hcv0, hwe⟩ := qd.sample_of_edge e
    have horient : ∃ a0 b0 : Fin t, s(a0, b0) ∈ S.E ∧ S.w s(a0, b0) = qd.Q.w e ∧
        qd.compMap a0 = some x' ∧ qd.compMap b0 = some z' := by
      rcases hstep with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u0, v0, huvE, hwe.symm, hu ▸ hcu0, hv ▸ hcv0⟩
      · exact ⟨v0, u0, by rwa [Sym2.eq_swap], by rw [Sym2.eq_swap]; exact hwe.symm, hv ▸ hcv0, hu ▸ hcu0⟩
    obtain ⟨a0, b0, habE, hwab, hca0, hcb0⟩ := horient
    have hxa : SubReachable Elight x a0 := (qd.compMap_eq_iff x a0 x' x' hcx hca0).mp rfl
    obtain ⟨d1, hd1_len, hd1_lt⟩ := hdetour x a0 hxa
    obtain ⟨p_rest, hprest_len, hprest_e⟩ := ih b0 y hcb0 hcy
    let p_full : SubWalk S.E x y := d1.append (.cons habE p_rest)
    refine ⟨p_full, ?_, ?_⟩
    · simp only [p_full, SubWalk.len_append, SubWalk.len, hwab, Multigraph.Walk.len,
        Multigraph.Walk.edges]
      have h1 : (((rest.edges + 1 + 1) * t : ℕ) : ℝ) * (a / (TParam t : ℝ) ^ 2) =
          (t : ℝ) * (a / (TParam t : ℝ) ^ 2) +
          (((rest.edges + 1) * t : ℕ) : ℝ) * (a / (TParam t : ℝ) ^ 2) := by
        push_cast; ring
      rw [h1]
      linarith
    · intro ed hed
      rcases hmem_append d1 (.cons habE p_rest) ed hed with hd | hr
      · exact Or.inl (hd1_lt ed hd)
      · simp only [SubWalk.edgeList, List.mem_cons] at hr
        rcases hr with rfl | hr'
        · right; simp only [Multigraph.Walk.maxEdge, hwab]; exact le_max_left _ _
        · rcases hprest_e ed hr' with hlt | hle
          · exact Or.inl hlt
          · right; simp only [Multigraph.Walk.maxEdge]; exact le_trans hle (le_max_right _ _)

/-- **Lemma 6.4 (`lem:quotlift`)**: For distinct connected sample vertices `x, y` with
minimum path bottleneck `β` and band anchor `a` (`a ≤ β < T * a`), their images in `Q_a`
are distinct, present, and connected, and their quotient distance `d` satisfies
`a ≤ β ≤ d ≤ d_S(x, y) ≤ d + a`. -/
theorem lem_quotlift {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    {x y : Fin t} (hxy : x ≠ y) {β a : ℝ} (ha : 0 < a)
    (hβ_lo : a ≤ β) (hβ_hi : β < (TParam t : ℝ) * a)
    (hreach_le : SubReachable (S.E.filter fun e => S.w e ≤ β) x y)
    (hnot_lt : ¬ SubReachable (S.E.filter fun e => S.w e < β) x y)
    (qd : QuotientData S a) :
    ∃ (x' y' : Fin qd.Q.n) (d dS : ℝ),
      qd.compMap x = some x' ∧
      qd.compMap y = some y' ∧
      x' ≠ y' ∧
      qd.Q.Reachable x' y' ∧
      qd.Q.dist x' y' = (d : WithTop ℝ) ∧
      dSub S.E S.w x y = (dS : WithTop ℝ) ∧
      a ≤ β ∧ β ≤ d ∧ d ≤ dS ∧ dS ≤ d + a := by
  have hT_ge : (4 * t : ℝ) ≤ (TParam t : ℝ) := by exact_mod_cast (TParam_ge (t := t))
  have ht_pos : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hT_gt_1 : (1 : ℝ) < (TParam t : ℝ) := by linarith
  have hT2_ge_t2 : (t : ℝ) ^ 2 ≤ (TParam t : ℝ) ^ 2 := by nlinarith
  have hT2_pos : (0 : ℝ) < (TParam t : ℝ) ^ 2 := by positivity
  have hlight_lt_β : a / (TParam t : ℝ) ^ 2 < β := by
    have h1 : a / (TParam t : ℝ) ^ 2 < a := by
      rw [div_lt_iff₀ hT2_pos]
      nlinarith
    linarith
  have hnot_light : ¬ SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y := by
    intro ⟨p⟩
    exact hnot_lt ⟨p.lift (fun e he => by
      obtain ⟨heE, hlt⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heE, lt_trans hlt hlight_lt_β⟩)⟩
  -- Sample distance `dS < T^2 * a`
  have hreach_S : SubReachable S.E x y := by
    obtain ⟨p⟩ := hreach_le
    exact ⟨p.lift (Finset.filter_subset _ _)⟩
  obtain ⟨dS, hdS_eq, hdS_nn, ⟨pS, hpS_len⟩, hpS_min⟩ :=
    dSub_eq_coe_of_reachable (fun _ he => S.w_nonneg he) hreach_S
  have hdS_lt : dS < (TParam t : ℝ) ^ 2 * a := by
    obtain ⟨p0⟩ := hreach_le
    let ⟨p1, hnodup, _, _⟩ := p0.toPath
    have hedges : p1.edges < t := p1.nodup_edges_lt hnodup
    have hle1 : p1.len S.w ≤ (p1.edges : ℝ) * β :=
      p1.len_le_edges_mul (fun e he => (Finset.mem_filter.mp (p1.edgeList_mem_E he)).2)
    have hp1S : dS ≤ p1.len S.w := by
      have := hpS_min (p1.lift (Finset.filter_subset _ _))
      rwa [p1.len_lift] at this
    have hβ_pos : 0 < β := lt_of_lt_of_le ha hβ_lo
    have hed_lt : (p1.edges : ℝ) < (t : ℝ) := by exact_mod_cast hedges
    have h1 : dS < (t : ℝ) * β := by nlinarith
    have h2 : (t : ℝ) * β < (TParam t : ℝ) * ((TParam t : ℝ) * a) := by nlinarith
    linarith [show (TParam t : ℝ) * ((TParam t : ℝ) * a) = (TParam t : ℝ) ^ 2 * a by ring]
  -- Every edge on the shortest walk `pS` has weight `≤ T^2 * a`
  have hpS_edges_le : ∀ e ∈ pS.edgeList, S.w e ≤ (TParam t : ℝ) ^ 2 * a := by
    intro e he
    have hmem_le_sum : ∀ (l : List (Sym2 (Fin t))), (∀ x ∈ l, 0 ≤ S.w x) →
        e ∈ l → S.w e ≤ (l.map S.w).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a' rest ihl =>
        intro hnn hm
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hrest_nn : 0 ≤ (rest.map S.w).sum :=
            List.sum_nonneg (fun r hr => by
              obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hr
              exact hnn x' (List.mem_cons_of_mem _ hx'))
          linarith
        · have ha_nn : 0 ≤ S.w a' := hnn a' (List.mem_cons_self ..)
          have hih := ihl (fun x' hx' => hnn x' (List.mem_cons_of_mem _ hx')) hm'
          linarith
    have hle_pS : S.w e ≤ pS.len S.w := by
      rw [pS.len_eq_edgeList_sum S.w]
      exact hmem_le_sum pS.edgeList (fun e' he' => S.w_nonneg (pS.edgeList_mem_E he')) he
    linarith
  -- Project `pS` to `Q_a`
  obtain ⟨x', y', q0, hcx, hcy, hq0_len⟩ := project_walk_to_quotient qd pS hpS_edges_le hnot_light
  have hx'y'_ne : x' ≠ y' := fun heq => hnot_light ((qd.compMap_eq_iff x y x' y' hcx hcy).mp heq)
  have hreach_Q : qd.Q.Reachable x' y' := ⟨q0⟩
  obtain ⟨d, hd_eq, hd_nn, ⟨q_opt, hq_opt_len⟩, hq_min⟩ := qd.Q.dist_eq_coe_of_reachable hreach_Q
  let ⟨q_simp, hq_nodup, hq_simp_len, _⟩ := q_opt.toPath
  have hq_simp_eq : q_simp.len = d := le_antisymm (hq_simp_len.trans hq_opt_len.le) (hq_min q_simp)
  have hd_le_dS : d ≤ dS := by
    calc d ≤ q0.len := hq_min q0
      _ ≤ pS.len S.w := hq0_len
      _ = dS := hpS_len
  -- Lift `q_simp` back to `S`
  obtain ⟨p_lift, hplift_len, hplift_e⟩ := lift_quotient_walk ha qd q_simp x y hcx hcy
  have hq_edges_lt : q_simp.edges < qd.Q.n := q_simp.nodup_edges_lt hq_nodup
  have hq_edges_le : q_simp.edges + 1 ≤ t := by have := qd.v_le_t; omega
  have hadd_le_a : (((q_simp.edges + 1) * t : ℕ) : ℝ) * (a / (TParam t : ℝ) ^ 2) ≤ a := by
    have h1 : (((q_simp.edges + 1) * t : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      have : (q_simp.edges + 1) * t ≤ t * t := Nat.mul_le_mul_right t hq_edges_le
      have hcast : (((q_simp.edges + 1) * t : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    have h2 : (t : ℝ) ^ 2 * (a / (TParam t : ℝ) ^ 2) ≤ a := by
      rw [mul_div_assoc', div_le_iff₀ hT2_pos]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have hdS_le : dS ≤ d + a := by
    calc dS ≤ p_lift.len S.w := hpS_min p_lift
      _ ≤ q_simp.len + (((q_simp.edges + 1) * t : ℕ) : ℝ) * (a / (TParam t : ℝ) ^ 2) := hplift_len
      _ ≤ d + a := by rw [hq_simp_eq]; linarith
  -- Lower bound `β ≤ d`
  have hβ_le_d : β ≤ d := by
    by_contra hlt_d
    push Not at hlt_d
    have hmax_lt : q_simp.maxEdge < β := lt_of_le_of_lt (q_simp.maxEdge_le_len.trans hq_simp_eq.le) hlt_d
    have hall_lt : ∀ e ∈ p_lift.edgeList, S.w e < β := by
      intro e he
      rcases hplift_e e he with h1 | h2
      · exact lt_trans h1 hlight_lt_β
      · exact lt_of_le_of_lt h2 hmax_lt
    -- Convert `p_lift` into a `SubWalk (S.E.filter (S.w · < β)) x y`
    have hrestrict : ∀ {u v : Fin t} (w : SubWalk S.E u v),
        (∀ e ∈ w.edgeList, S.w e < β) → SubReachable (S.E.filter fun e => S.w e < β) u v := by
      intro u v w
      induction w with
      | nil z => intro _; exact subReachable_refl _ z
      | @cons u1 v1 w1 h1 r ihr =>
        intro hall
        have hlt1 : S.w s(u1, v1) < β := hall _ (by simp [SubWalk.edgeList])
        obtain ⟨r'⟩ := ihr (fun e he => hall e (List.mem_cons_of_mem _ he))
        exact ⟨.cons (Finset.mem_filter.mpr ⟨h1, hlt1⟩) r'⟩
    exact hnot_lt (hrestrict p_lift hall_lt)
  exact ⟨x', y', d, dS, hcx, hcy, hx'y'_ne, hreach_Q, hd_eq, hdS_eq, hβ_lo, hβ_le_d, hd_le_dS, hdS_le⟩

/-! ### 4.5 Contraction Sweep Constructing All Quotients `Q_a` in `O((t + m) * u)` -/

/-- Advance the forest-edge cursor, contracting all forest edges with `T^2 * w < a`. -/
noncomputable def contractBelow {t : ℕ} (w : Sym2 (Fin t) → ℝ) (t2Exp : ℕ) (a : ℝ) :
    SmallLargeUF t → List (Fin t × Fin t) → Comp (SmallLargeUF t × List (Fin t × Fin t))
  | uf, [] => Comp.pure (uf, [])
  | uf, (u, v) :: rest =>
    Comp.bind (Comp.doubleReal t2Exp (w s(u, v))) fun scaled =>
    Comp.bind (Comp.realLt scaled a) fun isLight =>
      if isLight then
        Comp.bind (slUnion uf u v) fun res =>
          contractBelow w t2Exp a res.2.2.2 rest
      else
        Comp.pure (uf, (u, v) :: rest)

theorem contractBelow_spec {t : ℕ} (w : Sym2 (Fin t) → ℝ) (t2Exp : ℕ) (a : ℝ) :
    ∀ (fEdges : List (Fin t × Fin t)) (E_proc : Finset (Sym2 (Fin t))) (uf : SmallLargeUF t),
      SLInv E_proc uf →
      (∀ e ∈ E_proc, (2 : ℝ) ^ t2Exp * w e < a) →
      fEdges.Pairwise (fun p q => w s(p.1, p.2) ≤ w s(q.1, q.2)) →
      let res := (contractBelow w t2Exp a uf fEdges).val
      let E_all := E_proc ∪ (fEdges.map fun p => s(p.1, p.2)).toFinset
      let E_new := E_all.filter (fun e => (2 : ℝ) ^ t2Exp * w e < a)
      SLInv E_new res.1 ∧
      (∀ p ∈ res.2, a ≤ (2 : ℝ) ^ t2Exp * w s(p.1, p.2)) ∧
      res.2.Pairwise (fun p q => w s(p.1, p.2) ≤ w s(q.1, q.2)) ∧
      E_all = E_new ∪ (res.2.map fun p => s(p.1, p.2)).toFinset ∧
      res.2.length ≤ fEdges.length ∧
      (contractBelow w t2Exp a uf fEdges).cost + 2 * slPotential res.1 +
          (5 * t2Exp + 10) * res.2.length ≤
        (5 * t2Exp + 10) * fEdges.length + (5 * t2Exp + 3) + 2 * slPotential uf := by
  intro fEdges
  induction fEdges with
  | nil =>
    intro E_proc uf hinv hproc _
    simp only [contractBelow, Comp.pure_val, Comp.pure_cost, List.map_nil, List.toFinset_nil,
      Finset.union_empty, List.length_nil, mul_zero, zero_add]
    have hfilt : E_proc.filter (fun e => (2 : ℝ) ^ t2Exp * w e < a) = E_proc :=
      Finset.filter_eq_self.mpr hproc
    rw [hfilt]
    exact ⟨hinv, by simp, List.Pairwise.nil, rfl, le_refl 0, by omega⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro E_proc uf hinv hproc hsort
    obtain ⟨hp_le_rest, hrest_sort⟩ := List.pairwise_cons.mp hsort
    unfold contractBelow
    simp only [Comp.bind_val', Comp.bind_cost', Comp.doubleReal_val, Comp.doubleReal_cost,
      Comp.realLt_cost, List.length_cons]
    by_cases hlt : (2 : ℝ) ^ t2Exp * w s(u, v) < a
    · have hdec : (Comp.realLt ((2 : ℝ) ^ t2Exp * w s(u, v)) a).val = true := by
        simp [Comp.realLt, hlt]
      simp only [hdec, ↓reduceIte, Comp.bind_val', Comp.bind_cost']
      have hu_spec := slUnion_spec hinv u v
      set uf1 := (slUnion uf u v).val.2.2.2
      have hproc1 : ∀ e ∈ insert s(u, v) E_proc, (2 : ℝ) ^ t2Exp * w e < a := by
        intro e he; rcases Finset.mem_insert.mp he with rfl | he'
        · exact hlt
        · exact hproc e he'
      have hih := ih (insert s(u, v) E_proc) uf1 hu_spec.1 hproc1 hrest_sort
      have hE_eq : E_proc ∪ (((u, v) :: rest).map fun q => s(q.1, q.2)).toFinset =
          insert s(u, v) E_proc ∪ (rest.map fun q => s(q.1, q.2)).toFinset := by
        ext e; simp [or_left_comm, or_comm]
      rw [hE_eq]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by have := hih.2.2.2.2.1; omega, ?_⟩
      have hc1 : (slUnion uf u v).cost + 2 * slPotential uf1 ≤ 7 + 2 * slPotential uf := hu_spec.2.2.2.2
      have hc2 : (contractBelow w t2Exp a uf1 rest).cost +
          2 * slPotential (contractBelow w t2Exp a uf1 rest).val.1 +
          (5 * t2Exp + 10) * (contractBelow w t2Exp a uf1 rest).val.2.length ≤
          (5 * t2Exp + 10) * rest.length + (5 * t2Exp + 3) + 2 * slPotential uf1 := hih.2.2.2.2.2
      have hmul : (5 * t2Exp + 10) * (rest.length + 1) = (5 * t2Exp + 10) * rest.length + (5 * t2Exp + 10) := by ring
      omega
    · have hdec : (Comp.realLt ((2 : ℝ) ^ t2Exp * w s(u, v)) a).val = false := by
        simp [Comp.realLt, hlt]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      have hge_all : ∀ q ∈ (u, v) :: rest, a ≤ (2 : ℝ) ^ t2Exp * w s(q.1, q.2) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_of_not_gt hlt
        · have hle := hp_le_rest q hq'
          have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t2Exp := by positivity
          have := mul_le_mul_of_nonneg_left hle hpow_nn
          linarith [le_of_not_gt hlt]
      have hfilt : (E_proc ∪ (((u, v) :: rest).map fun q => s(q.1, q.2)).toFinset).filter
          (fun e => (2 : ℝ) ^ t2Exp * w e < a) = E_proc := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨he | ⟨q, hq, rfl⟩, hlt'⟩
          · exact he
          · linarith [hge_all q hq]
        · intro he; exact ⟨Or.inl he, hproc e he⟩
      rw [hfilt]
      refine ⟨hinv, hge_all, hsort, rfl, le_refl _, ?_⟩
      simp only [List.length_cons]
      omega

/-- Drop sorted edges with `T^2 * w < a` (lower cursor of band window). -/
noncomputable def dropBelow {t : ℕ} (w : Sym2 (Fin t) → ℝ) (t2Exp : ℕ) (a : ℝ) :
    List (Fin t × Fin t) → Comp (List (Fin t × Fin t))
  | [] => Comp.pure []
  | p :: rest =>
    Comp.bind (Comp.doubleReal t2Exp (w s(p.1, p.2))) fun scaled =>
    Comp.bind (Comp.realLt scaled a) fun isLight =>
      if isLight then dropBelow w t2Exp a rest
      else Comp.pure (p :: rest)

/-- Take prefix of sorted edges with `w ≤ T^2 * a` (upper cursor of band window). -/
noncomputable def takeUpTo {t : ℕ} (w : Sym2 (Fin t) → ℝ) (upper : ℝ) :
    List (Fin t × Fin t) → Comp (List (Fin t × Fin t))
  | [] => Comp.pure []
  | p :: rest =>
    Comp.bind (Comp.realLe (w s(p.1, p.2)) upper) fun ok =>
      if ok then
        Comp.bind (takeUpTo w upper rest) fun tl =>
          Comp.emit .arrayWrite (p :: tl)
      else
        Comp.pure []

theorem dropBelow_spec {t : ℕ} (w : Sym2 (Fin t) → ℝ) (t2Exp : ℕ) (a : ℝ) :
    ∀ es : List (Fin t × Fin t),
      es.Pairwise (fun p q => w s(p.1, p.2) ≤ w s(q.1, q.2)) →
      let out := (dropBelow w t2Exp a es).val
      out = es.filter (fun p => decide (a ≤ (2 : ℝ) ^ t2Exp * w s(p.1, p.2))) ∧
      out.Pairwise (fun p q => w s(p.1, p.2) ≤ w s(q.1, q.2)) ∧
      out.length ≤ es.length ∧
      (dropBelow w t2Exp a es).cost + (5 * t2Exp + 3) * out.length ≤
        (5 * t2Exp + 3) * es.length + (5 * t2Exp + 3) := by
  intro es
  induction es with
  | nil => intro _; simp [dropBelow]
  | cons p rest ih =>
    intro hsort
    obtain ⟨hp_le, hrest_sort⟩ := List.pairwise_cons.mp hsort
    unfold dropBelow
    simp only [Comp.bind_val', Comp.bind_cost', Comp.doubleReal_val, Comp.doubleReal_cost,
      Comp.realLt_cost, List.length_cons]
    by_cases hlt : (2 : ℝ) ^ t2Exp * w s(p.1, p.2) < a
    · have hdec : (Comp.realLt ((2 : ℝ) ^ t2Exp * w s(p.1, p.2)) a).val = true := by
        simp [Comp.realLt, hlt]
      simp only [hdec, ↓reduceIte]
      have hih := ih hrest_sort
      have hnot : ¬ (a ≤ (2 : ℝ) ^ t2Exp * w s(p.1, p.2)) := not_le_of_gt hlt
      refine ⟨by rw [List.filter_cons, if_neg (by simp [hnot])]; exact hih.1,
        hih.2.1, by have := hih.2.2.1; omega, ?_⟩
      have hc := hih.2.2.2
      have hmul : (5 * t2Exp + 3) * (rest.length + 1) = (5 * t2Exp + 3) * rest.length + (5 * t2Exp + 3) := by ring
      omega
    · have hdec : (Comp.realLt ((2 : ℝ) ^ t2Exp * w s(p.1, p.2)) a).val = false := by
        simp [Comp.realLt, hlt]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      have hge : a ≤ (2 : ℝ) ^ t2Exp * w s(p.1, p.2) := le_of_not_gt hlt
      have hall : ∀ q ∈ p :: rest, a ≤ (2 : ℝ) ^ t2Exp * w s(q.1, q.2) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hge
        · have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t2Exp := by positivity
          exact le_trans hge (mul_le_mul_of_nonneg_left (hp_le q hq') hpow_nn)
      have hfilt : (p :: rest).filter (fun q => decide (a ≤ (2 : ℝ) ^ t2Exp * w s(q.1, q.2))) = p :: rest :=
        List.filter_eq_self.mpr (fun q hq => decide_eq_true (hall q hq))
      refine ⟨hfilt.symm, hsort, le_refl _, ?_⟩
      simp only [List.length_cons]
      omega

theorem takeUpTo_spec {t : ℕ} (w : Sym2 (Fin t) → ℝ) (upper : ℝ) :
    ∀ es : List (Fin t × Fin t),
      es.Pairwise (fun p q => w s(p.1, p.2) ≤ w s(q.1, q.2)) →
      let out := (takeUpTo w upper es).val
      out = es.filter (fun p => decide (w s(p.1, p.2) ≤ upper)) ∧
      (takeUpTo w upper es).cost ≤ 2 * out.length + 1 := by
  intro es
  induction es with
  | nil => intro _; simp [takeUpTo]
  | cons p rest ih =>
    intro hsort
    obtain ⟨hp_le, hrest_sort⟩ := List.pairwise_cons.mp hsort
    unfold takeUpTo
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realLe_cost]
    by_cases hle : w s(p.1, p.2) ≤ upper
    · have hdec : (Comp.realLe (w s(p.1, p.2)) upper).val = true := by simp [Comp.realLe, hle]
      simp only [hdec, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      have hih := ih hrest_sort
      refine ⟨by rw [List.filter_cons, if_pos (decide_eq_true hle), hih.1], ?_⟩
      simp only [List.length_cons]
      have := hih.2; omega
    · have hdec : (Comp.realLe (w s(p.1, p.2)) upper).val = false := by simp [Comp.realLe, hle]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
      have hnone : ∀ q ∈ p :: rest, ¬ (w s(q.1, q.2) ≤ upper) := by
        intro q hq hqle
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hle hqle
        · exact hle (le_trans (hp_le q hq') hqle)
      have hfilt : (p :: rest).filter (fun q => decide (w s(q.1, q.2) ≤ upper)) = [] :=
        List.filter_eq_nil_iff.mpr (fun q hq => by simp [hnone q hq])
      exact ⟨hfilt.symm, by simp⟩

/-- Build a `Multigraph` on `v` vertices from a list of `m` edges `(u, v, w)` with nonnegative
weights in `O(v + m)` ops. -/
noncomputable def buildMultigraphFromEdges (v : ℕ) (es : List (Fin v × Fin v × ℝ))
    (hnn : ∀ e ∈ es, 0 ≤ e.2.2) : Comp Multigraph :=
  let m := es.length
  let uFn : Fin m → Fin v := fun i => (es[i.val]'i.isLt).1
  let vFn : Fin m → Fin v := fun i => (es[i.val]'i.isLt).2.1
  let wFn : Fin m → ℝ := fun i => (es[i.val]'i.isLt).2.2
  let adjFn : Fin v → List (Fin m) := fun x =>
    (List.finRange m).filter (fun e => decide (uFn e = x ∨ vFn e = x))
  have hadj_sum : (∑ x : Fin v, (adjFn x).length) ≤ 2 * m := by
    have hsum_ind : ∀ x : Fin v,
        (adjFn x).length = ∑ e : Fin m, if uFn e = x ∨ vFn e = x then 1 else 0 := by
      intro x
      dsimp only [adjFn]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      have hset : ((List.finRange m).filter (fun e => decide (uFn e = x ∨ vFn e = x))).toFinset =
          Finset.univ.filter (fun e : Fin m => uFn e = x ∨ vFn e = x) := by
        ext e; simp
      rw [hset, Finset.sum_boole, Nat.cast_id]
    simp_rw [hsum_ind]
    rw [Finset.sum_comm]
    calc ∑ e : Fin m, ∑ x : Fin v, (if uFn e = x ∨ vFn e = x then 1 else 0)
        ≤ ∑ e : Fin m, ((∑ x : Fin v, if uFn e = x then 1 else 0) +
            (∑ x : Fin v, if vFn e = x then 1 else 0)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => by split_ifs <;> omega
      _ = ∑ _e : Fin m, 2 := by
          refine Finset.sum_congr rfl fun e _ => by simp
      _ = 2 * m := by simp [mul_comm]
  Comp.emitN .arrayWrite (2 * v + 4 * m)
    { n := v
      m := m
      u := uFn
      v := vFn
      w := wFn
      w_nonneg := fun e => hnn _ (List.getElem_mem e.isLt)
      adj := adjFn
      adj_mem := fun x e => by simp [adjFn]
      adj_nodup := fun x => (List.nodup_finRange m).filter _
      adj_sum_len := hadj_sum }

/-- Assign temporary local vertex IDs `0 .. v - 1` to the distinct component representatives
appearing on a list of retained edges, in `O(m)` ops. -/
private def assignLocalIdsAux {t : ℕ} (comp : Fin t → Fin t) :
    List (Fin t × Fin t) → (Fin t → Option ℕ) → ℕ → Comp ((Fin t → Option ℕ) × ℕ)
  | [], idMap, nextId => Comp.pure (idMap, nextId)
  | (u, v) :: rest, idMap, nextId =>
    Comp.bind (Comp.emitN .arrayRead 2 (comp u, comp v)) fun cs =>
      if cs.1 = cs.2 then
        assignLocalIdsAux comp rest idMap nextId
      else
        Comp.bind (Comp.emit .arrayRead (idMap cs.1)) fun id1 =>
        let (idMap1, next1) := match id1 with
          | some _ => (idMap, nextId)
          | none => (Function.update idMap cs.1 (some nextId), nextId + 1)
        Comp.bind (Comp.emit .arrayRead (idMap1 cs.2)) fun id2 =>
        let (idMap2, next2) := match id2 with
          | some _ => (idMap1, next1)
          | none => (Function.update idMap1 cs.2 (some next1), next1 + 1)
        Comp.bind (Comp.emitN .arrayWrite 2 (idMap2, next2)) fun st2 =>
          assignLocalIdsAux comp rest st2.1 st2.2

private structure LocalIdInv {t : ℕ} (idMap : Fin t → Option ℕ) (nextId : ℕ) : Prop where
  lt_next : ∀ c k, idMap c = some k → k < nextId
  inj : ∀ c1 c2 k, idMap c1 = some k → idMap c2 = some k → c1 = c2
  card_eq : nextId = (Finset.univ.filter fun c : Fin t => (idMap c).isSome).card

private theorem localIdInv_step {t : ℕ} {idMap : Fin t → Option ℕ} {nextId : ℕ}
    (hinv : LocalIdInv idMap nextId) (c : Fin t) :
    let pair := match idMap c with
      | some _ => (idMap, nextId)
      | none => (Function.update idMap c (some nextId), nextId + 1)
    LocalIdInv pair.1 pair.2 ∧
    (pair.1 c).isSome ∧
    (∀ x k, idMap x = some k → pair.1 x = some k) ∧
    pair.2 ≤ nextId + 1 := by
  cases h : idMap c with
  | some k =>
    simp only [h]
    exact ⟨hinv, by simp [h], fun _ _ hx => hx, Nat.le_succ _⟩
  | none =>
    simp only [h]
    set idMap' := Function.update idMap c (some nextId)
    have hcard : (Finset.univ.filter fun x : Fin t => (idMap' x).isSome) =
        insert c (Finset.univ.filter fun x : Fin t => (idMap x).isSome) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idMap']
      by_cases hxc : x = c
      · subst hxc; simp [h]
      · simp [hxc, Function.update_of_ne hxc]
    have hc_not : c ∉ Finset.univ.filter (fun x : Fin t => (idMap x).isSome) := by simp [h]
    refine ⟨⟨?_, ?_, ?_⟩, by simp [idMap'], ?_, le_refl _⟩
    · intro x k hx
      by_cases hxc : x = c
      · subst hxc; simp only [idMap', Function.update_self, Option.some.injEq] at hx; omega
      · simp only [idMap', Function.update_of_ne hxc] at hx
        have := hinv.lt_next x k hx; omega
    · intro x1 x2 k h1 h2
      by_cases hx1 : x1 = c <;> by_cases hx2 : x2 = c
      · exact hx1.trans hx2.symm
      · subst hx1; simp only [idMap', Function.update_self, Option.some.injEq] at h1
        simp only [idMap', Function.update_of_ne hx2] at h2
        have := hinv.lt_next x2 k h2; omega
      · subst hx2; simp only [idMap', Function.update_self, Option.some.injEq] at h2
        simp only [idMap', Function.update_of_ne hx1] at h1
        have := hinv.lt_next x1 k h1; omega
      · simp only [idMap', Function.update_of_ne hx1] at h1
        simp only [idMap', Function.update_of_ne hx2] at h2
        exact hinv.inj x1 x2 k h1 h2
    · rw [hcard, Finset.card_insert_of_notMem hc_not, hinv.card_eq]
    · intro x k hx
      have hxc : x ≠ c := by intro heq; subst heq; rw [h] at hx; cases hx
      simp [idMap', Function.update_of_ne hxc, hx]

private theorem assignLocalIdsAux_spec {t : ℕ} (comp : Fin t → Fin t) :
    ∀ (es : List (Fin t × Fin t)) (idMap : Fin t → Option ℕ) (nextId : ℕ),
      LocalIdInv idMap nextId →
      let res := (assignLocalIdsAux comp es idMap nextId).val
      LocalIdInv res.1 res.2 ∧
      (∀ x k, idMap x = some k → res.1 x = some k) ∧
      (∀ p ∈ es, comp p.1 ≠ comp p.2 → (res.1 (comp p.1)).isSome ∧ (res.1 (comp p.2)).isSome) ∧
      res.2 ≤ nextId + 2 * (es.filter fun p => decide (comp p.1 ≠ comp p.2)).length ∧
      (assignLocalIdsAux comp es idMap nextId).cost ≤ 6 * es.length := by
  intro es
  induction es with
  | nil =>
    intro idMap nextId hinv
    simp only [assignLocalIdsAux, Comp.pure_val, Comp.pure_cost, List.filter_nil, List.length_nil,
      mul_zero, add_zero]
    exact ⟨hinv, fun _ _ h => h, by simp, le_refl _, le_refl _⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro idMap nextId hinv
    unfold assignLocalIdsAux
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
    by_cases heq : comp u = comp v
    · simp only [heq, ↓reduceIte]
      have hih := ih idMap nextId hinv
      refine ⟨hih.1, hih.2.1, fun q hq hne => ?_, ?_, by have := hih.2.2.2.2; omega⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd heq hne
        · exact hih.2.2.1 q hq' hne
      · rw [List.filter_cons, if_neg (by simp [heq])]; exact hih.2.2.2.1
    · simp only [heq, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        Comp.emitN_val, Comp.emitN_cost]
      have hs1 := localIdInv_step hinv (comp u)
      set p1 := match idMap (comp u) with
        | some _ => (idMap, nextId)
        | none => (Function.update idMap (comp u) (some nextId), nextId + 1)
      have hs2 := localIdInv_step hs1.1 (comp v)
      set p2 := match p1.1 (comp v) with
        | some _ => (p1.1, p1.2)
        | none => (Function.update p1.1 (comp v) (some p1.2), p1.2 + 1)
      have hih := ih p2.1 p2.2 hs2.1
      refine ⟨hih.1, fun x k hx => hih.2.1 x k (hs2.2.2.1 x k (hs1.2.2.1 x k hx)), ?_, ?_,
        by have := hih.2.2.2.2; omega⟩
      · intro q hq hne
        rcases List.mem_cons.mp hq with rfl | hq'
        · obtain ⟨ku, hku⟩ := Option.isSome_iff_exists.mp hs1.2.1
          obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp hs2.2.1
          exact ⟨by rw [hih.2.1 _ _ (hs2.2.2.1 _ _ hku)]; simp,
                 by rw [hih.2.1 _ _ hkv]; simp⟩
        · exact hih.2.2.1 q hq' hne
      · rw [List.filter_cons, if_pos (by simp [heq]), List.length_cons]
        have h1 := hs1.2.2.2; have h2 := hs2.2.2.2; have h3 := hih.2.2.2.1
        omega

/-- Map window edges with distinct contracted endpoints into local quotient edges `(Fin v × Fin v × ℝ)`. -/
private noncomputable def mapQuotientEdges {t v : ℕ} (w : Sym2 (Fin t) → ℝ)
    (comp : Fin t → Fin t) (idMap : Fin t → Option ℕ) (hv : ∀ c k, idMap c = some k → k < v) :
    List (Fin t × Fin t) → Comp (List (Fin v × Fin v × ℝ))
  | [] => Comp.pure []
  | (u, v') :: rest =>
    Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
      if comp u = comp v' then
        mapQuotientEdges w comp idMap hv rest
      else
        Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
          match h1 : idMap (comp u), h2 : idMap (comp v') with
          | some k1, some k2 =>
            Comp.bind (mapQuotientEdges w comp idMap hv rest) fun tl =>
              Comp.emit .arrayWrite ((⟨k1, hv (comp u) k1 h1⟩, ⟨k2, hv (comp v') k2 h2⟩, w s(u, v')) :: tl)
          | _, _ => mapQuotientEdges w comp idMap hv rest

private theorem mapQuotientEdges_spec {t v : ℕ} (w : Sym2 (Fin t) → ℝ)
    (comp : Fin t → Fin t) (idMap : Fin t → Option ℕ) (hv : ∀ c k, idMap c = some k → k < v) :
    ∀ es : List (Fin t × Fin t),
      (∀ p ∈ es, comp p.1 ≠ comp p.2 → (idMap (comp p.1)).isSome ∧ (idMap (comp p.2)).isSome) →
      let out := (mapQuotientEdges w comp idMap hv es).val
      out.length = (es.filter fun p => decide (comp p.1 ≠ comp p.2)).length ∧
      (∀ p ∈ es, comp p.1 ≠ comp p.2 →
        ∃ (k1 k2 : ℕ) (h1 : idMap (comp p.1) = some k1) (h2 : idMap (comp p.2) = some k2),
          (⟨k1, hv _ k1 h1⟩, ⟨k2, hv _ k2 h2⟩, w s(p.1, p.2)) ∈ out) ∧
      (∀ e ∈ out, ∃ p ∈ es, comp p.1 ≠ comp p.2 ∧
        idMap (comp p.1) = some e.1.val ∧ idMap (comp p.2) = some e.2.1.val ∧
        e.2.2 = w s(p.1, p.2)) ∧
      (mapQuotientEdges w comp idMap hv es).cost ≤ 5 * es.length := by
  intro es
  induction es with
  | nil => intro _; simp [mapQuotientEdges]
  | cons p rest ih =>
    rcases p with ⟨u, v'⟩
    intro hall
    have hrest : ∀ q ∈ rest, comp q.1 ≠ comp q.2 →
        (idMap (comp q.1)).isSome ∧ (idMap (comp q.2)).isSome :=
      fun q hq => hall q (List.mem_cons_of_mem _ hq)
    have hih := ih hrest
    unfold mapQuotientEdges
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
    by_cases heq : comp u = comp v'
    · simp only [heq, ↓reduceIte]
      refine ⟨by rw [List.filter_cons, if_neg (by simp [heq])]; exact hih.1,
        fun q hq hne => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd heq hne
          · exact hih.2.1 q hq' hne,
        fun e he => by
          obtain ⟨q, hq, hne, h1, h2, hw⟩ := hih.2.2.1 e he
          exact ⟨q, List.mem_cons_of_mem _ hq, hne, h1, h2, hw⟩,
        by have := hih.2.2.2; omega⟩
    · simp only [heq, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
      obtain ⟨hsu, hsv⟩ := hall (u, v') (List.mem_cons_self ..) heq
      obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp hsu
      obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp hsv
      split
      · rename_i a1 a2 heq1 heq2
        rw [hk1] at heq1; rw [hk2] at heq2
        injection heq1 with ha1; injection heq2 with ha2
        subst ha1; subst ha2
        simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
        refine ⟨by rw [List.filter_cons, if_pos (by simp [heq]), List.length_cons, hih.1],
          fun q hq hne => ?_, fun e he => ?_, by have := hih.2.2.2; omega⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨k1, k2, hk1, hk2, List.mem_cons_self ..⟩
          · obtain ⟨a, b, ha, hb, hm⟩ := hih.2.1 q hq' hne
            exact ⟨a, b, ha, hb, List.mem_cons_of_mem _ hm⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(u, v'), List.mem_cons_self .., heq, hk1, hk2, rfl⟩
          · obtain ⟨q, hq, hne, h1, h2, hw⟩ := hih.2.2.1 e he'
            exact ⟨q, List.mem_cons_of_mem _ hq, hne, h1, h2, hw⟩
      · exfalso
        rename_i hother
        exact hother k1 k2 hk1 hk2

/-- Construct `QuotientData S a` from the contracted `SmallLargeUF t` and the window edge list. -/
noncomputable def buildQuotientAt {t : ℕ} (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (uf : SmallLargeUF t)
    (huf_equiv : ∀ x y, uf.comp x = uf.comp y ↔
      SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y)
    (winEdges : List (Fin t × Fin t))
    (hwin_nodup : (winEdges.map fun p => s(p.1, p.2)).Nodup)
    (hwin_iff : ∀ e : Sym2 (Fin t),
      (∃ p ∈ winEdges, s(p.1, p.2) = e) ↔
      e ∈ S.E ∧ a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a) :
    Comp (QuotientData S a) :=
  let idComp := assignLocalIdsAux uf.comp winEdges (fun _ => none) 0
  let idRes := idComp.val
  have hid0 : LocalIdInv (fun _ : Fin t => (none : Option ℕ)) 0 :=
    ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), by simp⟩
  have hid := assignLocalIdsAux_spec uf.comp winEdges (fun _ => none) 0 hid0
  let mapComp := mapQuotientEdges S.w uf.comp idRes.1 hid.1.lt_next winEdges
  let qEdges := mapComp.val
  have hmap := mapQuotientEdges_spec S.w uf.comp idRes.1 hid.1.lt_next winEdges hid.2.2.1
  have hnn : ∀ e ∈ qEdges, 0 ≤ e.2.2 := by
    intro e he
    obtain ⟨p, hp, _, _, _, hw⟩ := hmap.2.2.1 e he
    rw [hw]
    exact S.w_nonneg ((hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩).1
  let mgComp := buildMultigraphFromEdges idRes.2 qEdges hnn
  let Q := mgComp.val
  have hQn : Q.n = idRes.2 := rfl
  let toFin : (k : ℕ) → k < idRes.2 → Fin Q.n := fun k hk => ⟨k, hQn.symm ▸ hk⟩
  let compMap : Fin t → Option (Fin Q.n) := fun x =>
    (idRes.1 (uf.comp x)).attach.map fun ⟨k, hk⟩ => toFin k (hid.1.lt_next _ k hk)
  have hcompMap_none : ∀ x, idRes.1 (uf.comp x) = none → compMap x = none := by
    intro x hx; simp [compMap, hx]
  have hcompMap_some : ∀ x k (hk : idRes.1 (uf.comp x) = some k),
      compMap x = some (toFin k (hid.1.lt_next _ k hk)) := by
    intro x k hk; simp [compMap, hk]
  Comp.bind idComp fun _ =>
  Comp.bind mapComp fun _ =>
  Comp.bind mgComp fun _ =>
  Comp.pure
    { Q := Q
      v_le_t := by
        rw [hQn, hid.1.card_eq]
        calc (Finset.univ.filter fun c : Fin t => (idRes.1 c).isSome).card
            ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = t := by simp
      v_le_two_m := by
        change idRes.2 ≤ 2 * qEdges.length
        rw [hmap.1]
        have h1 : idRes.2 ≤ 0 + 2 * (winEdges.filter fun p => decide (uf.comp p.1 ≠ uf.comp p.2)).length :=
          hid.2.2.2.1
        omega
      compMap := compMap
      compMap_congr := fun x y hr => by
        have hceq : uf.comp x = uf.comp y := (huf_equiv x y).mpr hr
        cases hcx : idRes.1 (uf.comp x) with
        | none =>
          rw [hcompMap_none x hcx, hcompMap_none y (by rw [← hceq, hcx])]
        | some k =>
          have hcy : idRes.1 (uf.comp y) = some k := by rw [← hceq, hcx]
          rw [hcompMap_some x k hcx, hcompMap_some y k hcy]
      compMap_eq_iff := fun x y x' y' hx' hy' => by
        cases hcx : idRes.1 (uf.comp x) with
        | none => rw [hcompMap_none x hcx] at hx'; cases hx'
        | some kx =>
          cases hcy : idRes.1 (uf.comp y) with
          | none => rw [hcompMap_none y hcy] at hy'; cases hy'
          | some ky =>
            rw [hcompMap_some x kx hcx] at hx'
            rw [hcompMap_some y ky hcy] at hy'
            have hx'' := Option.some.inj hx'
            have hy'' := Option.some.inj hy'
            subst hx''; subst hy''
            rw [← huf_equiv x y]
            constructor
            · intro hfin
              have hk : kx = ky := congrArg Fin.val hfin
              subst hk
              exact hid.1.inj _ _ kx hcx hcy
            · intro hceq
              rw [hceq] at hcx
              have hk : kx = ky := Option.some.inj (hcx.symm.trans hcy)
              ext; exact hk
      edge_of_sample := fun u v huvE hge hle hnr => by
        obtain ⟨p, hp, hpeq⟩ := (hwin_iff s(u, v)).mpr ⟨huvE, hge, hle⟩
        have hcomp_ne : uf.comp p.1 ≠ uf.comp p.2 := by
          intro hceq
          have hreach := (huf_equiv p.1 p.2).mp hceq
          rw [Sym2.eq_iff] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnr hreach
          · exact hnr (subReachable_symm hreach)
        obtain ⟨k1, k2, hk1, hk2, hmem⟩ := hmap.2.1 p hp hcomp_ne
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        let e : Fin Q.m := ⟨idx, hidx_lt⟩
        have hue : Q.u e = toFin k1 (hid.1.lt_next _ k1 hk1) := by
          ext; change (qEdges[idx]'hidx_lt).1.val = k1; rw [hidx_eq]
        have hve : Q.v e = toFin k2 (hid.1.lt_next _ k2 hk2) := by
          ext; change (qEdges[idx]'hidx_lt).2.1.val = k2; rw [hidx_eq]
        have hwe : Q.w e = S.w s(p.1, p.2) := by
          change (qEdges[idx]'hidx_lt).2.2 = _; rw [hidx_eq]
        rw [hpeq] at hwe
        rw [Sym2.eq_iff] at hpeq
        rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨toFin k1 (hid.1.lt_next _ k1 hk1), toFin k2 (hid.1.lt_next _ k2 hk2), e,
            ?_, ?_, Or.inl ⟨hue, hve⟩, hwe⟩
          · rw [← h1]; exact hcompMap_some p.1 k1 hk1
          · rw [← h2]; exact hcompMap_some p.2 k2 hk2
        · refine ⟨toFin k2 (hid.1.lt_next _ k2 hk2), toFin k1 (hid.1.lt_next _ k1 hk1), e,
            ?_, ?_, Or.inr ⟨hue, hve⟩, hwe⟩
          · rw [← h2]; exact hcompMap_some p.2 k2 hk2
          · rw [← h1]; exact hcompMap_some p.1 k1 hk1
      sample_of_edge := fun e => by
        have hmem : qEdges[e.val]'e.isLt ∈ qEdges := List.getElem_mem e.isLt
        obtain ⟨p, hp, _, hk1, hk2, hw⟩ := hmap.2.2.1 _ hmem
        obtain ⟨hpE, hpge, hple⟩ := (hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩
        refine ⟨p.1, p.2, hpE, hpge, hple, ?_, ?_, hw⟩
        · rw [hcompMap_some p.1 _ hk1]; rfl
        · rw [hcompMap_some p.2 _ hk2]; rfl
      m_le_window := by
        change qEdges.length ≤ _
        rw [hmap.1]
        have hsub : (winEdges.map fun p => s(p.1, p.2)).toFinset ⊆
            S.E.filter (fun e => a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a) := by
          intro e he
          simp only [List.mem_toFinset, List.mem_map] at he
          obtain ⟨p, hp, rfl⟩ := he
          have h := (hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩
          exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
        calc (winEdges.filter fun p => decide (uf.comp p.1 ≠ uf.comp p.2)).length
            ≤ winEdges.length := List.length_filter_le _ _
          _ = (winEdges.map fun p => s(p.1, p.2)).length := (List.length_map _).symm
          _ = (winEdges.map fun p => s(p.1, p.2)).toFinset.card :=
              (List.toFinset_card_of_nodup hwin_nodup).symm
          _ ≤ (S.E.filter fun e => a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a).card :=
              Finset.card_le_card hsub }

theorem buildQuotientAt_cost_le {t : ℕ} (S : SampleGraph t) (a : ℝ) (ha : 0 < a)
    (uf : SmallLargeUF t)
    (huf_equiv : ∀ x y, uf.comp x = uf.comp y ↔
      SubReachable (S.E.filter fun e => S.w e < a / (TParam t : ℝ) ^ 2) x y)
    (winEdges : List (Fin t × Fin t))
    (hwin_nodup : (winEdges.map fun p => s(p.1, p.2)).Nodup)
    (hwin_iff : ∀ e : Sym2 (Fin t),
      (∃ p ∈ winEdges, s(p.1, p.2) = e) ↔
      e ∈ S.E ∧ a / (TParam t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam t : ℝ) ^ 2 * a) :
    (buildQuotientAt S a ha uf huf_equiv winEdges hwin_nodup hwin_iff).cost ≤
      19 * winEdges.length := by
  have hid0 : LocalIdInv (fun _ : Fin t => (none : Option ℕ)) 0 :=
    ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), by simp⟩
  have hid := assignLocalIdsAux_spec uf.comp winEdges (fun _ => none) 0 hid0
  have hmap := mapQuotientEdges_spec S.w uf.comp
    (assignLocalIdsAux uf.comp winEdges (fun _ => none) 0).val.1 hid.1.lt_next winEdges hid.2.2.1
  unfold buildQuotientAt buildMultigraphFromEdges
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.pure_cost, add_zero]
  have h1 := hid.2.2.2.2
  have h2 := hmap.2.2.2
  have h3 : (assignLocalIdsAux uf.comp winEdges (fun _ => none) 0).val.2 ≤ 2 * winEdges.length := by
    have := hid.2.2.2.1
    have hfl := List.length_filter_le (fun p : Fin t × Fin t => decide (uf.comp p.1 ≠ uf.comp p.2)) winEdges
    omega
  have h4 : (mapQuotientEdges S.w uf.comp
      (assignLocalIdsAux uf.comp winEdges (fun _ => none) 0).val.1 hid.1.lt_next winEdges).val.length ≤
      winEdges.length := by
    rw [hmap.1]; exact List.length_filter_le _ _
  omega

/-- **Total Quotient Size Bound (Section 6.2)**:
For a family of band anchors increasing by factor `T ≥ 2`, the sum of `|V(Q_a)| + |E(Q_a)|`
across all bands is at most `15 * |E(S)|`. -/
theorem sum_quotient_sizes_le {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length),
      (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :
    (∑ b : Fin anchors.length, ((qds b).Q.n + (qds b).Q.m)) ≤ 15 * S.E.card := by
  have hT2 : (2 : ℝ) ≤ (TParam t : ℝ) := by
    have := TParam_ge (t := t)
    exact_mod_cast (show 2 ≤ TParam t by omega)
  have hsum_m : (∑ b : Fin anchors.length, (qds b).Q.m) ≤ 5 * S.E.card := by
    calc ∑ b : Fin anchors.length, (qds b).Q.m
        ≤ ∑ b : Fin anchors.length,
            (S.E.filter fun e => anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val]).card :=
          Finset.sum_le_sum fun b _ => (qds b).m_le_window
      _ = ∑ b : Fin anchors.length, ∑ e ∈ S.E,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ S.E, ∑ b : Fin anchors.length,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ S.E, 5 := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_bands_containing_weight_le_five hT2 (S.w_pos e he) hpos hstep
      _ = 5 * S.E.card := by simp [mul_comm]
  calc ∑ b : Fin anchors.length, ((qds b).Q.n + (qds b).Q.m)
      ≤ ∑ b : Fin anchors.length, (3 * (qds b).Q.m) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := (qds b).v_le_two_m; omega
    _ = 3 * ∑ b : Fin anchors.length, (qds b).Q.m := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * (5 * S.E.card) := Nat.mul_le_mul_left 3 hsum_m
    _ = 15 * S.E.card := by ring

/-! Erased-reference interfaces for actual retained-record quotient construction.
These aliases expose existing proofs without adding runtime primitives. -/
abbrev QuotientLocalIdInv := @LocalIdInv
abbrev assignQuotientLocalIdsReference := @assignLocalIdsAux
abbrev assignQuotientLocalIdsReference_spec := @assignLocalIdsAux_spec
noncomputable abbrev mapQuotientEdgesReference := @mapQuotientEdges
noncomputable abbrev mapQuotientEdgesReference_spec := @mapQuotientEdges_spec

theorem kruskalLoop_parent_inc {t : ℕ} (S : SampleGraph t)
    (assigned : List (ℕ × Fin t × Fin t))
    (hperm : (assigned.map Prod.snd).Perm S.edgeList)
    (hsort : assigned.Pairwise (fun a b => S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2))) :
    ∀x p,(kruskalLoop S.w (kruskalInit t) assigned).val.parent x=some p → x.val<p.val := by
  have hloop := kruskalLoop_spec S.w assigned ∅ (kruskalInit t) (kruskalInit_inv S.w) (by simp) hsort
    (fun q hq =>S.edgeList_ne (hperm.subset (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  exact fun x p h =>(hloop.1.parent_inc x p h).1

theorem assignQuotientLocalIdsReference_nil {t : ℕ} (comp : Fin t→Fin t)
    (ids : Fin t→Option ℕ) (next : ℕ) :
    assignQuotientLocalIdsReference comp [] ids next=Comp.pure (ids,next) := rfl

theorem assignQuotientLocalIdsReference_cons {t : ℕ} (comp : Fin t→Fin t)
    (u v : Fin t) (rest : List (Fin t×Fin t)) (ids : Fin t→Option ℕ) (next : ℕ) :
    assignQuotientLocalIdsReference comp ((u,v)::rest) ids next=
      Comp.bind (Comp.emitN .arrayRead 2 (comp u,comp v)) (fun cs =>
        if cs.1=cs.2 then assignQuotientLocalIdsReference comp rest ids next else
        Comp.bind (Comp.emit .arrayRead (ids cs.1)) (fun id1 =>
        let (ids1,next1) := match id1 with
          | some _ =>(ids,next)
          | none =>(Function.update ids cs.1 (some next),next+1)
        Comp.bind (Comp.emit .arrayRead (ids1 cs.2)) (fun id2 =>
        let (ids2,next2) := match id2 with
          | some _ =>(ids1,next1)
          | none =>(Function.update ids1 cs.2 (some next1),next1+1)
        Comp.bind (Comp.emitN .arrayWrite 2 (ids2,next2)) (fun st =>
          assignQuotientLocalIdsReference comp rest st.1 st.2)))) := rfl

theorem mapQuotientEdgesReference_nil {t v : ℕ} (w : Sym2 (Fin t)→ℝ)
    (comp : Fin t→Fin t) (ids : Fin t→Option ℕ) (hv : ∀c k,ids c=some k→k<v) :
    mapQuotientEdgesReference w comp ids hv []=Comp.pure [] := rfl

theorem mapQuotientEdgesReference_cons {t v : ℕ} (w : Sym2 (Fin t)→ℝ)
    (comp : Fin t→Fin t) (ids : Fin t→Option ℕ) (hv : ∀c k,ids c=some k→k<v)
    (u z : Fin t) (rest : List (Fin t×Fin t)) :
    mapQuotientEdgesReference w comp ids hv ((u,z)::rest)=
      Comp.bind (Comp.emitN .arrayRead 2 ()) (fun _ =>
        if comp u=comp z then mapQuotientEdgesReference w comp ids hv rest else
        Comp.bind (Comp.emitN .arrayRead 2 ()) (fun _ =>
          match h1 : ids (comp u),h2 : ids (comp z) with
          | some k1,some k2 =>
            Comp.bind (mapQuotientEdgesReference w comp ids hv rest) (fun tail =>
              Comp.emit .arrayWrite ((⟨k1,hv (comp u) k1 h1⟩,⟨k2,hv (comp z) k2 h2⟩,w s(u,z))::tail))
          | _,_ =>mapQuotientEdgesReference w comp ids hv rest)) := rfl

theorem quotientLocalIdInv_empty (t : ℕ) : QuotientLocalIdInv (fun _ : Fin t =>none) 0 :=
  ⟨(by intro c k h;cases h),(by intro c d k h;cases h),(by simp)⟩

theorem quotientLocalIdInv_lt_next {t : ℕ} {ids : Fin t→Option ℕ} {next : ℕ}
    (h : QuotientLocalIdInv ids next) : ∀c k,ids c=some k→k<next := h.lt_next

theorem quotientLocalIdInv_inj {t : ℕ} {ids : Fin t→Option ℕ} {next : ℕ}
    (h : QuotientLocalIdInv ids next) : ∀c d k,ids c=some k→ids d=some k→c=d := h.inj

theorem quotientLocalIdInv_card_eq {t : ℕ} {ids : Fin t→Option ℕ} {next : ℕ}
    (h : QuotientLocalIdInv ids next) : next=(Finset.univ.filter fun c : Fin t =>(ids c).isSome).card := h.card_eq

end SSSP.Routing
