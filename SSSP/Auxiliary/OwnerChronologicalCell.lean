import SSSP.Auxiliary.OwnerChronologicalPosting
import SSSP.Auxiliary.OwnerCellReady
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerClockProvenance_clear (I : OwnerSchedulerIndex D cert hmst) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hc : OwnerClockProvenance D cert hmst I current clock) (a : Fin I.A) :
    OwnerClockProvenance D cert hmst I current (Function.update clock a 0) := by
  intro b
  by_cases hb : b = a
  · subst b; exact Or.inl (Function.update_self _ _ _)
  · rw [Function.update_of_ne hb]; exact hc b

theorem ownerCleanFrontiers_update_clock (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerCleanFrontiers D cert hmst I clock st) (a : Fin I.A) (time : ℝ)
    (localSt : OwnerLocalState D cert hmst I a) (hclean : CleanBefore localSt (I.localRoot a) time) :
    OwnerCleanFrontiers D cert hmst I (Function.update clock a time)
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro b s hslot
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self] at hslot ⊢
    cases hslot
    exact hclean
  · simp only [Function.update_of_ne hb] at hslot ⊢
    exact hc b s hslot

/-- Actual local execution and all newly logged retained exits preserve global
pending frontiers. Expired atoms use the zero proof clock; surviving atoms advance
to the actual cell end. These proof clocks do not alter runtime state. -/
theorem ownerVisitAtomCell_chronological (I : OwnerSchedulerIndex D cert hmst)
    (ha : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    (st : OwnerSchedulerState D cert hmst I)
    (hc : OwnerCleanFrontiers D cert hmst I clock st) (hs : OwnerLocalStructural D cert hmst I st)
    (a : Fin I.A) (hfamily : I.familyOf a = source.family)
    (localSt : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some localSt)
    (hready : OwnerCellReady D cert hmst I a source.left (st.deadline a) localSt) :
    let time := if (source.right : WithTop ℝ) ≤ st.deadline a then source.right else 0
    let nextClock := Function.update clock a time
    OwnerClockProvenance D cert hmst I current nextClock ∧
      OwnerCleanFrontiers D cert hmst I nextClock
        (ownerVisitAtomCell D cert hmst I a source.left source.right st).val := by
  classical
  obtain ⟨cuts,ghost,hstruct,hghost,hfeas,hclean,hclip,hlive⟩ := hready
  have hwidth : source.right = source.left + I.width (I.familyOf a) := by
    rw [hfamily]
    exact I.activation_width current source hsource
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) source.left source.right (st.deadline a) none (localSt,[])).val
  obtain ⟨cuts',ghost',hf',hs',hg',hclean',hclip',hlive'⟩ := ownerCell_local_semantics D cert hmst I a
    source.left source.right (st.deadline a) hwidth cuts localSt ghost hstruct hghost hfeas hclean hclip hlive
  let time := if (source.right : WithTop ℝ) ≤ st.deadline a then source.right else 0
  let nextClock := Function.update clock a time
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  have hnext : OwnerClockProvenance D cert hmst I current nextClock := by
    dsimp only [nextClock,time]
    split_ifs with hcap
    · exact ownerClockProvenance_update D cert hmst I current clock hclock a source hsource hfamily.symm
    · exact ownerClockProvenance_clear D cert hmst I current clock hclock a
  have hlocalclean : CleanBefore res.1 (I.localRoot a) time := by
    dsimp only [time]
    split_ifs with hcap
    · intro x hx
      rcases hclean' x hx with h | h
      · exact h
      · exact le_of_lt (lt_of_le_of_lt hcap h)
    · intro x hx
      have ht := hf'.tent_feas x
      rw [ownerRoot_targetDist D cert] at ht
      exact (WithTop.coe_le_coe.mpr (J_aux_nonneg D cert _)).trans ht
  have hc1 : OwnerCleanFrontiers D cert hmst I nextClock st1 :=
    ownerCleanFrontiers_update_clock D cert hmst I clock st hc a time res.1 hlocalclean
  have hs1 : OwnerLocalStructural D cert hmst I st1 :=
    ownerLocalStructural_local_update D cert hmst I st hs a res.1 ⟨cuts',ghost',hs',hg'⟩
  have hevents : ∀ x d, (x,d) ∈ res.2 → source.left ≤ d ∧ d < source.right := by
    exact visitNodeLogged_events_window (I.evalAux a) source.left source.right
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) source.left source.right (st.deadline a) none localSt []
      (le_refl _) (le_refl _) (by intro x d h; cases h)
  have hout := ownerProcessEmissionLog_chronological D cert hmst I ha current nextClock hnext source hsource
    a hfamily res.2 hevents st1 hc1 hs1
  refine ⟨hnext,?_⟩
  simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot] using hout

end SSSP.Auxiliary
