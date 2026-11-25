import SSSP.Evaluation.ProtectedLeaf
import SSSP.Evaluation.ProtectedContracts

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Emitting an exact protected leaf and retiring its singleton subtree preserves
all global protected lifecycle obligations. -/
theorem emit_leaf_protectedLifecycle {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (y : Fin D.N) (d : ℝ)
    (hLife : ProtectedLifecycle H ONH st) (htop : st.emitted y = ⊤)
    (hexact : H.Protected y → (d : WithTop ℝ) = targetDist phys H.sources (D.proj y)) :
    ProtectedLifecycle H ONH
      { st with
        emitted := Function.update st.emitted y (d : WithTop ℝ)
        status := Function.update st.status (ONH.leaf y) .retired} := by
  let s1 : EvalState ONH hN := {st with emitted := Function.update st.emitted y (d : WithTop ℝ)}
  have hperm : ∀ z (a : ℝ), st.emitted z = (a : WithTop ℝ) → s1.emitted z = (a : WithTop ℝ) := by
    intro z a ha
    by_cases heq : z = y
    · subst z; rw [htop] at ha; cases ha
    · exact (Function.update_of_ne heq _ _).trans ha
  have hl1 : ProtectedLifecycle H ONH s1 := by
    refine ⟨?_, ?_⟩
    · intro z hz hne
      by_cases heq : z = y
      · subst z; exact (Function.update_self _ _ _).trans (hexact hz)
      · change Function.update st.emitted y (d : WithTop ℝ) z = _
        rw [Function.update_of_ne heq]
        exact hLife.emitted_exact z hz (by simpa only [s1, Function.update_of_ne heq] using hne)
    · intro X hX z hz hanc
      exact protected_emission_preserved H st s1 hperm hz (hLife.retired_complete X hX z hz hanc)
  apply retire_protected_lifecycle H ONH s1 (ONH.leaf y) hl1
  intro z hz hanc
  have heq := eq_of_isAncestor_leaf ONH hanc
  subst z
  exact (Function.update_self _ _ _).trans (hexact hz)

/-- Full protected semantics of the actual evaluator leaf branch. -/
theorem visitNode_leaf_protected {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (aux : EvalAux ONH) (fuel : ℕ) (y : Fin D.N)
    (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (hs : st.status (ONH.leaf y) = .unopened) (htop : st.emitted y = ⊤)
    (hf : FeasInv ONH H.sources st) (hLife : ProtectedLifecycle H ONH st)
    (hBefore : ProtectedBefore H ONH st (ONH.leaf y) u)
    (hAvail : H.Protected y → targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) →
      Nonempty (AvailableSuffix H st (ONH.leaf y) y))
    (hCap : targetDist phys H.sources (D.proj y) ≤ cap) :
    ProtectedLifecycle H ONH (visitNode aux (fuel + 1) (ONH.leaf y) u v cap parentB st).val ∧
    ProtectedBefore H ONH (visitNode aux (fuel + 1) (ONH.leaf y) u v cap parentB st).val (ONH.leaf y) v := by
  simp only [visitNode, Comp.bind_val', Comp.emit_val, hs, isInternal_leaf_false,
    Bool.false_eq_true, ↓reduceIte, ONH.rep_leaf]
  cases hd : (checkDue u v cap (st.tent y)).val with
  | none =>
    refine ⟨hLife, ?_⟩
    intro z hz hanc htime
    have heq := eq_of_isAncestor_leaf ONH hanc
    subst z
    obtain ⟨A⟩ := hAvail hz htime
    have hready := (ready_suffix_leaf_exact H st y A).2
    cases hdelta : targetDist phys H.sources (D.proj y) with
    | top => rw [hdelta] at htime; exact False.elim (not_top_lt htime)
    | coe d =>
      have hu : u ≤ d := by
        by_contra hlt
        have he := hBefore y hz (ONH.forest.isAncestor_refl _) (by rw [hdelta]; exact WithTop.coe_lt_coe.mpr (not_le.mp hlt))
        rw [htop, hdelta] at he
        cases he
      have hcheck := ((checkDue_spec u v cap (st.tent y)).1 d).mpr
        ⟨hready.trans hdelta, hu, WithTop.coe_lt_coe.mp (hdelta ▸ htime), hdelta ▸ hCap⟩
      rw [hd] at hcheck
      cases hcheck
  | some d =>
    obtain ⟨htent, hu, hv, hc⟩ := ((checkDue_spec u v cap (st.tent y)).1 d).mp hd
    have hexact : H.Protected y → (d : WithTop ℝ) = targetDist phys H.sources (D.proj y) := by
      intro hy
      have htime : targetDist phys H.sources (D.proj y) < (v : WithTop ℝ) :=
        (hf.tent_feas y).trans_lt (htent ▸ WithTop.coe_lt_coe.mpr hv)
      obtain ⟨A⟩ := hAvail hy htime
      exact htent.symm.trans (ready_suffix_leaf_exact H st y A).2
    let s1 : EvalState ONH hN :=
      { st with
        emitted := Function.update st.emitted y (d : WithTop ℝ)
        status := Function.update st.status (ONH.leaf y) .retired}
    have hLife1 := emit_leaf_protectedLifecycle H st y d hLife htop hexact
    simp only [Comp.bind_val', Comp.emitN_val]
    have hLifeF : ProtectedLifecycle H ONH (relaxOutAdj d (D.outAdj y) s1).val :=
      protectedLifecycle_of_same_emitted_status H s1 _
        (relaxOutAdj_emitted_eq _ _ _) (relaxOutAdj_status_eq _ _ _) hLife1
    refine ⟨hLifeF, ?_⟩
    intro z hz hanc htime
    have heq := eq_of_isAncestor_leaf ONH hanc
    subst z
    have hem : (relaxOutAdj d (D.outAdj y) s1).val.emitted y = (d : WithTop ℝ) := by
      rw [relaxOutAdj_emitted_eq]; exact Function.update_self _ _ _
    exact hem.trans (hexact hz)

end SSSP.Evaluation
