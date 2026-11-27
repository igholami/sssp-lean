import SSSP.Auxiliary.OwnerReadyPosting
import SSSP.Auxiliary.OwnerChronologicalCell
import SSSP.Evaluation.LoggedFeasibility
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerVisitAtomCell_readyFor (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (eligible : Fin I.A → Prop) (a : Fin I.A) (ha : I.familyOf a = source.family)
    (st : OwnerSchedulerState D cert hmst I) (hr : OwnerStorageReady D cert hmst I st)
    (hready : OwnerReadyFor D cert hmst I eligible clock st)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (hselected : OwnerCellReady D cert hmst I a source.left (st.deadline a) s) :
    let nextClock := Function.update clock a (if (source.right : WithTop ℝ) ≤ st.deadline a then source.right else 0)
    OwnerReadyFor D cert hmst I (fun b => eligible b ∧ (b ≠ a ∨ (source.right : WithTop ℝ) ≤ st.deadline a))
      nextClock (ownerVisitAtomCell D cert hmst I a source.left source.right st).val := by
  classical
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) source.left source.right (st.deadline a) none (s,[])).val
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  let nextClock := Function.update clock a (if (source.right : WithTop ℝ) ≤ st.deadline a then source.right else 0)
  have hw : source.right = source.left + I.width (I.familyOf a) := by
    rw [ha]; exact I.activation_width current source hsource
  have hp : OwnerClockProvenance D cert hmst I current nextClock := by
    dsimp only [nextClock]
    split_ifs
    · exact ownerClockProvenance_update D cert hmst I current clock hclock a source hsource ha.symm
    · exact ownerClockProvenance_clear D cert hmst I current clock hclock a
  have hready1 : OwnerReadyFor D cert hmst I
      (fun b => eligible b ∧ (b ≠ a ∨ (source.right : WithTop ℝ) ≤ st.deadline a)) nextClock st1 := by
    intro b hb t ht
    by_cases heq : b = a
    · subst b
      have hcap : (source.right : WithTop ℝ) ≤ st.deadline a := hb.2.resolve_left (not_ne_iff.mpr rfl)
      simp only [st1,Function.update_self] at ht
      cases ht
      simpa only [nextClock,Function.update_self,if_pos hcap] using
        ownerCellReady_visit D cert hmst I a source.left source.right (st.deadline a) s hselected hw hcap
    · simp only [st1,Function.update_of_ne heq] at ht
      simpa only [nextClock,Function.update_of_ne heq] using hready b hb.1 t ht
  have hevents : ∀ x d, (x,d) ∈ res.2 → source.left ≤ d ∧ d < source.right :=
    visitNodeLogged_events_window (I.evalAux a) source.left source.right
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) source.left source.right (st.deadline a) none s []
      (le_refl _) (le_refl _) (by intro x d h; cases h)
  obtain ⟨cuts,ghost,hstruct,hghost,hfeas,hclean,hclip,hlive⟩ := hselected
  have htrace := visitNodeLogged_traceInv (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) source.left source.right (st.deadline a) none s []
    (structInv_emissionTraceInv_nil hstruct)
  have hf := ownerCell_local_semantics D cert hmst I a source.left source.right (st.deadline a)
    hw cuts s ghost hstruct hghost hfeas hclean hclip hlive
  obtain ⟨cuts',ghost',hfeas',hstruct',hghost',hclean',hclip',hlive'⟩ := hf
  have hvalues : ∀ x d, (x,d) ∈ res.2 → targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (d : WithTop ℝ) := by
    intro x d hd
    have hemit := htrace.consistent x d hd
    have hv := hfeas'.emit_feas x
    rw [hemit] at hv
    exact hv
  have hout := ownerProcessEmissionLog_readyFor D cert hmst I hc current _ nextClock hp source hsource
    a ha res.2 hevents hvalues st1 (ownerStorageReady_local_update D cert hmst I st hr a res.1) hready1
  simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hs] using hout
end SSSP.Auxiliary
