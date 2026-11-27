import SSSP.Auxiliary.OwnerRegistrationSemantics
import SSSP.Auxiliary.OwnerChronologicalCell
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerRegistrationInv_post_list (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (offers : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerRegistrationInv D cert hmst I clock st)
    (hf : ∀ v d, (v,d) ∈ offers → targetDist (auxGraph D cert).toMultigraph
      [(auxRoot D cert,0)] v ≤ (d : WithTop ℝ))
    (ht : ∀ v d, (v,d) ∈ offers → ∀ hv : v ≠ auxRoot D cert, clock (I.atomOfVertex v hv) ≤ d) :
    OwnerRegistrationInv D cert hmst I clock (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact h
  | cons offer rest ih =>
    exact ih _ (ownerRegistrationInv_post D cert hmst I clock st h offer.1 offer.2
      (hf _ _ (List.mem_cons_self ..)) (ht _ _ (List.mem_cons_self ..)))
      (fun v d hm => hf v d (List.mem_cons_of_mem _ hm))
      (fun v d hm => ht v d (List.mem_cons_of_mem _ hm))

/-- Joint invariant preservation over the genuine incremental exit log. -/
theorem ownerProcessEmissionLog_registrationInv (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I m clock)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (a : Fin I.A) (hfamily : I.familyOf a = cell.family)
    (events : EmissionLog (I.bundle a).cap.D)
    (hevents : ∀ x d, (x,d) ∈ events → cell.left ≤ d ∧ d < cell.right)
    (hfeas : ∀ x d, (x,d) ∈ events → targetDist (auxGraph D cert).toMultigraph
      [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj x) ≤ (d : WithTop ℝ))
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerRegistrationInv D cert hmst I clock st) :
    OwnerRegistrationInv D cert hmst I clock (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact h
  | cons event rest ih =>
    rcases event with ⟨x,d⟩
    have hd := hevents x d (List.mem_cons_self ..)
    have hf := scanOwnerExits_offers_feasible D cert I.exitIndex [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) d (hfeas x d (List.mem_cons_self ..))
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ he => he) [] (by intro v z hz; cases hz)
    have hsf : ∀ hv : (I.bundle a).cap.D.proj x ≠ auxRoot D cert,
        I.familyOf (I.atomOfVertex ((I.bundle a).cap.D.proj x) hv) = cell.family := by
      intro hv
      exact (congrArg I.familyOf (ownerIndex_atomOf_localCopy D cert hmst I a x hv)).trans hfamily
    have ht := ownerScanExits_clock_bound D cert hmst I hc m clock hclock
      ((I.bundle a).cap.D.proj x) d cell hcell hsf hd.1 hd.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ he => he) [] (by intro v z hm; cases hm)
    exact ih (fun x d hm => hevents x d (List.mem_cons_of_mem _ hm))
      (fun x d hm => hfeas x d (List.mem_cons_of_mem _ hm)) _
      (ownerRegistrationInv_post_list D cert hmst I clock _ st h hf ht)

/-- Replacing a registered local state leaves all unopened-atom key bounds
intact while advancing only its own proof clock. -/
theorem ownerRegistrationInv_registered_local_update (I : OwnerSchedulerIndex D cert hmst)
    (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerRegistrationInv D cert hmst I clock st) (a : Fin I.A) (hr : st.registered a = true)
    (s : OwnerLocalState D cert hmst I a) (time : ℝ)
    (hs : ∃ cuts ghost, StructInv (I.bundle a).onh cuts s (fun _ => False) ∧
      GhostInv (I.bundle a).onh s ghost (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] s)
    (hclean : CleanBefore s (I.localRoot a) time) :
    OwnerRegistrationInv D cert hmst I (Function.update clock a time)
      {st with localState := Function.update st.localState a (some s)} := by
  have hfalse : st.registered a = false → False := by rw [hr]; intro h; cases h
  refine ⟨ownerStorageReady_local_update D cert hmst I st h.storage a s,
    ownerLocalStructural_local_update D cert hmst I st h.structural a s hs,
    ownerPending_local_update_unopened D cert hmst I st h.unopened a s (fun _ he => False.elim (hfalse he)),
    ownerPendingLower_local_update D cert hmst I st h.lower a s (fun _ he => False.elim (hfalse he)),
    h.keys,?_,ownerCleanFrontiers_update_clock D cert hmst I clock st h.clean a time s hclean,
    ownerLabelsFeasible_local_update D cert hmst I [(auxRoot D cert,0)] st h.feasible a s
      ⟨hf.tent_feas,hf.emit_feas⟩,
    ownerLocalFeasible_local_update D cert hmst I [(auxRoot D cert,0)] st h.localFeasible a s hf⟩
  intro b hb
  have hba : b ≠ a := by intro he; subst b; exact hfalse hb
  rw [Function.update_of_ne hba]
  exact h.keyClean b hb

/-- The actual complete registered-atom visit, including all emitted exits,
preserves the full pending, feasibility, and temporal invariant. -/
theorem ownerVisitAtomCell_registrationInv (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I m clock)
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerRegistrationInv D cert hmst I clock st)
    (a : Fin I.A) (hfamily : I.familyOf a = cell.family) (hreg : st.registered a = true)
    (s : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hready : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s) :
    let time := if (cell.right : WithTop ℝ) ≤ st.deadline a then cell.right else 0
    let nextClock := Function.update clock a time
    OwnerClockProvenance D cert hmst I m nextClock ∧
      OwnerRegistrationInv D cert hmst I nextClock
        (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val := by
  classical
  obtain ⟨cuts,ghost,hstruct,hghost,hfeas,hclean,hclip,hlive⟩ := hready
  have hwidth : cell.right = cell.left + I.width (I.familyOf a) := by
    rw [hfamily]
    exact I.activation_width m cell hcell
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) cell.left cell.right (st.deadline a) none (s,[])).val
  obtain ⟨cuts',ghost',hf',hs',hg',hclean',hclip',hlive'⟩ := ownerCell_local_semantics D cert hmst I a
    cell.left cell.right (st.deadline a) hwidth cuts s ghost hstruct hghost hfeas hclean hclip hlive
  let time := if (cell.right : WithTop ℝ) ≤ st.deadline a then cell.right else 0
  let nextClock := Function.update clock a time
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  have hnext : OwnerClockProvenance D cert hmst I m nextClock := by
    dsimp only [nextClock,time]
    split_ifs
    · exact ownerClockProvenance_update D cert hmst I m clock hclock a cell hcell hfamily.symm
    · exact ownerClockProvenance_clear D cert hmst I m clock hclock a
  have hlocal : CleanBefore res.1 (I.localRoot a) time := by
    dsimp only [time]
    split_ifs with hcap
    · intro x hx
      rcases hclean' x hx with he | he
      · exact he
      · exact le_of_lt (lt_of_le_of_lt hcap he)
    · intro x hx
      have ht := hf'.tent_feas x
      rw [ownerRoot_targetDist D cert] at ht
      exact (WithTop.coe_le_coe.mpr (J_aux_nonneg D cert _)).trans ht
  have h1 : OwnerRegistrationInv D cert hmst I nextClock st1 :=
    ownerRegistrationInv_registered_local_update D cert hmst I clock st h a hreg res.1 time
      ⟨cuts',ghost',hs',hg'⟩ hf' hlocal
  have hevents : ∀ x d, (x,d) ∈ res.2 → cell.left ≤ d ∧ d < cell.right :=
    visitNodeLogged_events_window (I.evalAux a) cell.left cell.right
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) cell.left cell.right (st.deadline a) none s []
      (le_refl _) (le_refl _) (by intro x d hm; cases hm)
  have htrace := visitNodeLogged_traceInv (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) cell.left cell.right (st.deadline a) none s [] (structInv_emissionTraceInv_nil hstruct)
  have hfevents := emissionTraceInv_events_feasible hf' htrace
  have hout := ownerProcessEmissionLog_registrationInv D cert hmst I hc m nextClock hnext cell hcell
    a hfamily res.2 hevents hfevents st1 h1
  refine ⟨hnext,?_⟩
  simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot] using hout
end SSSP.Auxiliary
