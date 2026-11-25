import SSSP.Evaluation.ProtectedAvailability
import SSSP.Evaluation.SlotCost

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Completed earlier roots provide a ready suffix for every outstanding
protected target in the current root, without a length restriction on crossings. -/
theorem availableSuffix_root_of_earlier_complete
    {phys : Multigraph} {D : StateGraph phys} (H : SeededOrderedHierarchy D)
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (hf : LabelsFeasible H.sources st)
    (hemit : ∀ x, H.Protected x → st.emitted x ≠ ⊤ →
      st.emitted x = targetDist phys H.sources (D.proj x))
    (hrelax : ∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) →
      ∀ e ∈ D.outAdj x, st.emitted (D.dst e) ≠ ⊤ ∨
        st.tent (D.dst e) ≤ ((d + D.len e : ℝ) : WithTop ℝ))
    (hinit : ∀ x, st.tent x ≤ H.initOffer x)
    (r : Fin ONH.K) (hr : r ∈ ONH.rootOrder)
    (hprev : ∀ a, ONH.forest.parent a = none →
      ONH.rootOrder.idxOf a < ONH.rootOrder.idxOf r →
      ∀ y, H.Protected y → ONH.forest.IsAncestor a (ONH.leaf y) →
        st.emitted y = targetDist phys H.sources (D.proj y))
    {y : Fin D.N} (hp : H.Protected y)
    (hy : ONH.forest.IsAncestor r (ONH.leaf y)) (htop : st.emitted y = ⊤) :
    Nonempty (AvailableSuffix H st r y) := by
  classical
  obtain ⟨w⟩ := hp
  have hroot : ONH.forest.rootOf r = r := by
    exact ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_rootOf r)
      (ONH.forest.isAncestor_refl r)
      (by rw [ONH.forest.depth_rootOf, ONH.forest.depth_root r ((ONH.rootOrder_mem r).mp hr)])
  rcases StateGraph.Walk.staysIn_or_lastEntrance
    (fun z => ONH.forest.IsAncestor r (ONH.leaf z)) w.walk hy with
    hstay | ⟨a, b, pre, e, hs, hd, post, hna, hstay, hlen⟩
  · apply availableSuffix_of_posted H st hf hemit hrelax r w.walk w (.nil w.start)
    · simp only [StateGraph.Walk.len, zero_add]
    · exact hstay
    · exact htop
    · right
      simpa only [StateGraph.Walk.len, add_zero, w.init_eq] using hinit w.start
  · let qa : D.Walk a y := .cons e hs hd post
    have hsplit : w.walk.len = pre.len + qa.len := by
      simpa only [qa, StateGraph.Walk.len, add_assoc] using hlen
    have hpa := H.protected_of_witness_split w pre qa hsplit
    have hpt := H.prefix_tight w.init_eq pre qa (by
      rw [StateGraph.Walk.len_append, ← hsplit]; exact w.tight)
    have hb := StateGraph.Walk.staysIn_start post hstay
    have hrootb : ONH.forest.rootOf (ONH.leaf b) = r := by
      rw [ONH.forest.rootOf_eq_of_isAncestor hb, hroot]
    have hne : ONH.forest.rootOf (ONH.leaf a) ≠ r := by
      intro heq
      apply hna
      simpa only [heq] using ONH.forest.isAncestor_rootOf (ONH.leaf a)
    have hidx := ONH.rootOrder_topo e
    rw [hs, hd, hrootb] at hidx
    have hema := hprev (ONH.forest.rootOf (ONH.leaf a))
      (ONH.forest.parent_rootOf _) (hidx hne) a hpa (ONH.forest.isAncestor_rootOf _)
    have hem : st.emitted a = ((w.startVal + pre.len : ℝ) : WithTop ℝ) := hema.trans hpt.symm
    have hn := hrelax a _ hem e ((D.outAdj_mem a e).mpr hs)
    rw [hd] at hn
    let pb := pre.append (.cons e hs hd (.nil b))
    have hpblen : pb.len = pre.len + D.len e := by
      simp only [pb, StateGraph.Walk.len_append, StateGraph.Walk.len, add_zero]
    apply availableSuffix_of_posted H st hf hemit hrelax r post w pb
    · rw [hpblen]
      exact hlen
    · exact hstay
    · exact htop
    · rcases hn with hn | hn
      · exact Or.inl hn
      · right
        simpa only [hpblen, add_assoc] using hn

end SSSP.Evaluation
