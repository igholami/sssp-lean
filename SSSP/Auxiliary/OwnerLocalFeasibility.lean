import SSSP.Auxiliary.OwnerSchedulerStructural
import SSSP.Auxiliary.OwnerSchedulerFeasibility
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Full per-local feasibility includes every active internal expiry, so it can
be passed directly to the next actual recursive local cell call. -/
def OwnerLocalFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a localSt, st.localState a = some localSt → FeasInv (I.bundle a).onh sources localSt

theorem ownerLocalFeasible_local_update (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerLocalFeasible D cert hmst I sources st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hf : FeasInv (I.bundle a).onh sources localSt) :
    OwnerLocalFeasible D cert hmst I sources
      {st with localState := Function.update st.localState a (some localSt)} := by
  intro a' s hs
  by_cases ha : a' = a
  · subst a'
    simp only [Function.update_self] at hs
    cases hs
    exact hf
  · simp only [Function.update_of_ne ha] at hs
    exact h a' s hs

/-- A concrete posted offer bounded below by physical source distance preserves
all local tentative and emitted label feasibility. -/
theorem ownerPostPending_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I sources st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hvbound : targetDist (auxGraph D cert).toMultigraph sources v ≤ (value : WithTop ℝ)) :
    OwnerLocalFeasible D cert hmst I sources (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => exact hf
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      have hv' : targetDist (auxGraph D cert).toMultigraph sources
          ((I.bundle a).cap.D.proj (I.native v hv)) ≤ (value : WithTop ℝ) := by
        simpa only [a, I.native_proj] using hvbound
      obtain ⟨cuts,ghost,hsLocal,hgLocal⟩ := hstruct a localSt hs
      have hlocal : FeasInv (I.bundle a).onh sources localSt' :=
        decreaseLeaf_feas hsLocal (hf a localSt hs) _ _ hv'
      have hnew := ownerLocalFeasible_local_update D cert hmst I sources st hf a localSt' hlocal
      cases hg : st.registered a
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hnew
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          exact hnew
      · exact hnew
  · exact hf

theorem ownerPostOfferList_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (offers : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I sources st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hoff : ∀ v d, (v,d) ∈ offers →
      targetDist (auxGraph D cert).toMultigraph sources v ≤ (d : WithTop ℝ)) :
    OwnerLocalFeasible D cert hmst I sources
      (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hf
  | cons offer rest ih =>
    exact ih _ (ownerPostPending_localFeasible D cert hmst I sources _ _ st hf hstruct
      (hoff offer.1 offer.2 (List.mem_cons_self ..)))
      (ownerPostPending_localStructural D cert hmst I _ _ st hstruct)
      (fun v d h => hoff v d (List.mem_cons_of_mem _ h))

theorem ownerInitializeLocals_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (as : List (Fin I.A))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I sources st) :
    OwnerLocalFeasible D cert hmst I sources
      (ownerInitializeLocals D cert hmst I as st).val := by
  induction as generalizing st with
  | nil => exact hf
  | cons a rest ih =>
    have hlocal := initEvalState_feasible (I.bundle a).onh (I.localN_pos a)
      sources (fun _ => ⊤) (fun _ => le_top)
    exact ih _ (ownerLocalFeasible_local_update D cert hmst I sources st hf a _
      hlocal)


theorem ownerInitializeFamilies_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (fs : List (Fin I.F))
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerLocalFeasible D cert hmst I sources st) :
    OwnerLocalFeasible D cert hmst I sources (ownerInitializeFamilies D cert hmst I fs st).val := by
  intro a localSt hs
  rw [(ownerInitializeFamilies_slots D cert hmst I fs st).2.2] at hs
  exact hf a localSt hs

theorem ownerProcessEmissionLog_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (a : Fin I.A)
    (events : EmissionLog (I.bundle a).cap.D) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I sources st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (hevents : ∀ x d, (x,d) ∈ events →
      targetDist (auxGraph D cert).toMultigraph sources ((I.bundle a).cap.D.proj x) ≤ (d : WithTop ℝ)) :
    OwnerLocalFeasible D cert hmst I sources (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hf
  | cons event rest ih =>
    rcases event with ⟨x,d⟩
    have hoff := scanOwnerExits_offers_feasible D cert I.exitIndex sources
      ((I.bundle a).cap.D.proj x) d (hevents x d (List.mem_cons_self ..))
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)) (fun _ he => he)
      [] (by intro v z h; cases h)
    exact ih _ (ownerPostOfferList_localFeasible D cert hmst I sources _ st hf hs hoff)
      (ownerPostOfferList_localStructural D cert hmst I _ st hs)
      (fun x d hx => hevents x d (List.mem_cons_of_mem _ hx))

theorem ownerSeedUpperBounds_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hf
  | cons v rest ih =>
    have hb : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤
        (I.exitIndex.upper v : WithTop ℝ) := by
      rw [I.exitIndex.upper_eq, ownerRoot_targetDist D cert]
      exact WithTop.coe_le_coe.mpr (J_aux_sandwich D cert hmst v).2.1
    exact ih _ (ownerPostPending_localFeasible D cert hmst I _ _ _ st hf hs hb)
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)

theorem ownerSeedRootEdges_localFeasible (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m))
    (hes : ∀ e ∈ es, e ∈ (auxGraph D cert).adj (auxRoot D cert))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hs : OwnerLocalStructural D cert hmst I st) :
    OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hf
  | cons e rest ih =>
    have hstep := ownerExitHead_step D cert (hes e (List.mem_cons_self ..))
    have hb : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        (ownerExitHead D cert (auxRoot D cert) e) ≤ ((auxGraph D cert).w e : WithTop ℝ) := by
      rw [targetDist_single]
      simpa [Multigraph.Walk.len] using (auxGraph D cert).toMultigraph.dist_le_walk
        (.cons e hstep (.nil (ownerExitHead D cert (auxRoot D cert) e)))
    simp only [ownerSeedRootEdges, Comp.bind_val', Comp.emitN_val, Comp.emit_val]
    have hb' : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        (if decide ((auxGraph D cert).u e = auxRoot D cert) then (auxGraph D cert).v e
          else (auxGraph D cert).u e) ≤ ((auxGraph D cert).w e : WithTop ℝ) := by
      by_cases hforward : (auxGraph D cert).u e = auxRoot D cert <;>
        simpa [ownerExitHead,hforward] using hb
    exact ih (fun e he => hes e (List.mem_cons_of_mem _ he)) _
      (ownerPostPending_localFeasible D cert hmst I _ _ _ st hf hs hb')
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)

/-- The concrete owner scheduler initializer establishes full recursive local
feasibility, including permanent expiry bounds, before its first activation. -/
theorem ownerInitialize_localFeasible (I : OwnerSchedulerIndex D cert hmst) :
    OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] (ownerInitialize D cert hmst I).val := by
  let st0 := ownerEmptyState D cert hmst I
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A) st0).val
  let st2 := (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1).val
  have he : OwnerLocalStructural D cert hmst I st0 := by intro a localSt h; cases h
  have hfe : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st0 := by intro a localSt h; cases h
  have hs : OwnerLocalStructural D cert hmst I st2 :=
    ownerInitializeFamilies_localStructural D cert hmst I _ _
      (ownerInitializeLocals_localStructural D cert hmst I _ _ he)
  have hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st2 :=
    ownerInitializeFamilies_localFeasible D cert hmst I _ _ _
      (ownerInitializeLocals_localFeasible D cert hmst I _ _ _ hfe)
  exact ownerSeedRootEdges_localFeasible D cert hmst I _ (fun _ h => h) _
    (ownerSeedUpperBounds_localFeasible D cert hmst I _ st2 hf hs)
    (ownerSeedUpperBounds_localStructural D cert hmst I _ st2 hs)

end SSSP.Auxiliary
