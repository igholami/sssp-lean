import SSSP.Evaluation.ProtectedOpening
import SSSP.Evaluation.ProtectedProgress
import SSSP.Evaluation.PortionTopology

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- The last entrance to the current child has an emitted predecessor: it is
resolved either in an earlier portion or in an earlier child of this portion. -/
theorem tight_crossing_predecessor_processed {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) {X c : Fin ONH.K}
    (hXI : ONH.isInternal X = true) (hpc : ONH.forest.parent c = some X)
    (u v : ℝ) (hwidth : v - u ≤ ONH.nu X)
    (hbefore : ProtectedBefore H ONH st X u)
    (hearlier : ∀ d, ONH.forest.parent d = some X →
      (ONH.childOrder X).idxOf d < (ONH.childOrder X).idxOf c →
      ProtectedBefore H ONH st d v)
    {y : Fin D.N} (A : AvailableSuffix H st X y)
    (hytime : targetDist phys H.sources (D.proj y) < (v : WithTop ℝ))
    (a b : Fin D.N) (pre : D.Walk A.entry a)
    (e : Fin D.M) (hs : D.src e = a) (hd : D.dst e = b) (post : D.Walk b y)
    (hXa : ONH.forest.IsAncestor X (ONH.leaf a))
    (hna : ¬ ONH.forest.IsAncestor c (ONH.leaf a))
    (hstay : StateGraph.Walk.StaysIn (fun z => ONH.forest.IsAncestor c (ONH.leaf z)) post)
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
      have hne : d ≠ c := fun heq => hna (heq ▸ had)
      have hbc := StateGraph.Walk.staysIn_start post hstay
      have hidx := portion_crossing_forward ONH hXI hpd hpc hne e
        (by rw [hs]; exact had) (by rw [hd]; exact hbc)
        u v da (da + D.len e) (not_lt.mp hlt) hbv rfl hwidth
      exact hearlier d hpd hidx a hprotected had (by rw [hda]; exact WithTop.coe_lt_coe.mpr hav)
  rw [hdone, hda]
  exact WithTop.coe_ne_top

end SSSP.Evaluation
