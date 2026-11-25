import SSSP.Evaluation.ProtectedCrossing

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- States below a consecutive interval of children. -/
def RunBelow {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K) (lo hi : ℕ)
    (z : Fin D.N) : Prop :=
  ∃ d, ONH.forest.parent d = some X ∧
    lo ≤ (ONH.childOrder X).idxOf d ∧ (ONH.childOrder X).idxOf d ≤ hi ∧
    ONH.forest.IsAncestor d (ONH.leaf z)

theorem run_crossing_predecessor_processed {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) {X : Fin ONH.K} (lo hi : ℕ)
    (hXI : ONH.isInternal X = true)
    (u v : ℝ) (hwidth : v - u ≤ ONH.nu X)
    (hbefore : ProtectedBefore H ONH st X u)
    (hearlier : ∀ d, ONH.forest.parent d = some X →
      (ONH.childOrder X).idxOf d < lo →
      ProtectedBefore H ONH st d v)
    {y : Fin D.N} (A : AvailableSuffix H st X y)
    (hytime : targetDist phys H.sources (D.proj y) < (v : WithTop ℝ))
    (a b : Fin D.N) (pre : D.Walk A.entry a)
    (e : Fin D.M) (hs : D.src e = a) (hd : D.dst e = b) (post : D.Walk b y)
    (hXa : ONH.forest.IsAncestor X (ONH.leaf a))
    (hna : ¬ RunBelow ONH X lo hi a)
    (hstay : StateGraph.Walk.StaysIn (RunBelow ONH X lo hi) post)
    (hlen : A.suffix.len = pre.len + D.len e + post.len) : st.emitted a ≠ ⊤ := by
  let pa := A.prefixWalk.append pre
  let qa : D.Walk a y := .cons e hs hd post
  have hsplit : A.witness.walk.len = pa.len + qa.len := by
    simp only [pa, qa, StateGraph.Walk.len_append, StateGraph.Walk.len]
    rw [A.length_eq, hlen]
    ring
  have hprotected := H.protected_of_witness_split A.witness pa qa hsplit
  have hta := H.prefix_tight A.witness.init_eq pa qa (by
    rw [StateGraph.Walk.len_append, ← hsplit]; exact A.witness.tight)
  let da := A.witness.startVal + pa.len
  have hda : targetDist phys H.sources (D.proj a) = (da : WithTop ℝ) := hta.symm
  have hty : A.witness.startVal + A.witness.walk.len < v := by
    rw [← A.witness.tight] at hytime
    exact WithTop.coe_lt_coe.mp hytime
  have hbv : da + D.len e < v := by
    simp only [qa, StateGraph.Walk.len] at hsplit
    dsimp only [da]
    linarith [post.len_nonneg]
  have hav : da < v := by linarith [D.len_nonneg e]
  have hdone : st.emitted a = targetDist phys H.sources (D.proj a) := by
    by_cases hlt : da < u
    · exact hbefore a hprotected hXa (by rw [hda]; exact WithTop.coe_lt_coe.mpr hlt)
    · obtain ⟨d, hpd, had⟩ := child_below_of_internal ONH hXI hXa
      obtain ⟨db, hpdb, hlob, hhib, hbc⟩ := StateGraph.Walk.staysIn_start post hstay
      have hne : d ≠ db := by
        intro heq
        exact hna ⟨db, hpdb, hlob, hhib, heq ▸ had⟩
      have hidx := portion_crossing_forward ONH hXI hpd hpdb hne e
        (by rw [hs]; exact had) (by rw [hd]; exact hbc)
        u v da (da + D.len e) (not_lt.mp hlt) hbv rfl hwidth
      have hidxlo : (ONH.childOrder X).idxOf d < lo := by
        by_contra hn
        have hlow : lo ≤ (ONH.childOrder X).idxOf d := by omega
        have hhigh : (ONH.childOrder X).idxOf d ≤ hi := by omega
        exact hna ⟨d, hpd, hlow, hhigh, had⟩
      exact hearlier d hpd hidxlo a hprotected had (by rw [hda]; exact WithTop.coe_lt_coe.mpr hav)
  rw [hdone, hda]
  exact WithTop.coe_ne_top

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

theorem runBelow_iff_leafPos {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X : Fin ONH.K}
    (hXI : ONH.isInternal X = true) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < (ONH.childOrder X).length) (z : Fin D.N) :
    RunBelow ONH X lo hi z ↔
      runLeafLo ONH X lo ≤ (ONH.leafPos z).val ∧
        (ONH.leafPos z).val < runLeafHi ONH X hi := by
  rw [(runLeaf_spec ONH hXI hlo hhi).2.2 z]
  constructor
  · rintro ⟨d, hpd, hlow, hhigh, had⟩
    have hmem := (ONH.childOrder_mem X d).mpr hpd
    have hidx := List.idxOf_lt_length_iff.mpr hmem
    refine ⟨_, hidx, hlow, hhigh, ?_⟩
    simpa only [List.getElem_idxOf hidx] using had
  · rintro ⟨t, ht, hlow, hhigh, had⟩
    let d := (ONH.childOrder X)[t]'ht
    have hmem : d ∈ ONH.childOrder X := List.getElem_mem ht
    have hidx := List.idxOf_lt_length_iff.mpr hmem
    have hget : (ONH.childOrder X)[(ONH.childOrder X).idxOf d]'hidx =
        (ONH.childOrder X)[t]'ht := List.getElem_idxOf hidx
    have heq : (ONH.childOrder X).idxOf d = t :=
      (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp hget
    exact ⟨d, (ONH.childOrder_mem X d).mp hmem, heq ▸ hlow, heq ▸ hhigh, had⟩

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A minimum bounded below by the portion start and above by a due finite
frontier timestamp must itself be due. -/
theorem checkDue_of_frontier_bound (u v d : ℝ) (cap key : WithTop ℝ)
    (hlower : (u : WithTop ℝ) ≤ key) (hupper : key ≤ (d : WithTop ℝ))
    (hbefore : d < v) (hcap : (d : WithTop ℝ) ≤ cap) :
    ∃ a, (checkDue u v cap key).val = some a := by
  cases key with
  | top => exact False.elim ((WithTop.coe_ne_top : (d : WithTop ℝ) ≠ ⊤)
      (top_unique hupper))
  | coe a =>
    refine ⟨a, ((checkDue_spec u v cap (a : WithTop ℝ)).1 a).mpr ?_⟩
    exact ⟨rfl, WithTop.coe_le_coe.mp hlower,
      lt_of_le_of_lt (WithTop.coe_le_coe.mp hupper) hbefore, hupper.trans hcap⟩

end SSSP.Evaluation
