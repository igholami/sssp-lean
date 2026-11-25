import SSSP.Auxiliary.OwnerSchedulerFeasibility
import SSSP.Auxiliary.OwnerSchedulerStructural
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- A finite family key is certified by a genuine feasible tentative offer in
that physical atom. The witness is proof-only, never a scheduler oracle. -/
def OwnerFamilyKeysFeasible (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ f p (z : ℝ), st.familyKeys f p = (z : WithTop ℝ) →
    ∃ u, u ∈ atomOf D cert (I.rep (I.familyOrder f p)) ∧ J_aux D cert u ≤ z

/-- A valid concrete family find-min query selects one of the certified physical
atom witnesses, including when several family keys have the same finite value. -/
theorem ownerFamily_minimum_witness (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerFamilyKeysFeasible D cert hmst I st)
    (f : Fin I.F) (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (cuts : Finset ℕ) (hc : ValidCuts (I.familySize f) cuts)
    (hs : splitFindminSFM.Valid sfm (st.familyKeys f) cuts)
    (p : Fin (I.familySize f)) (z : ℝ)
    (hz : (splitFindminSFM.findMin sfm p).val.key = (z : WithTop ℝ)) :
    ∃ u, u ∈ atomOf D cert (I.rep (I.familyOrder f (splitFindminSFM.findMin sfm p).val.idx)) ∧
      J_aux D cert u ≤ z := by
  have hfm := (splitFindminSFM.findMin_spec sfm (st.familyKeys f) cuts p hc hs).1
  have hkey : (splitFindminSFM.findMin sfm p).val.key =
      st.familyKeys f (splitFindminSFM.findMin sfm p).val.idx := by
    rw [hfm]
    exact (rangeMin_key_spec (st.familyKeys f)
      (lt_of_le_of_lt (intervalLo_le cuts p.val)
        (lt_intervalHi (I.familySize f) cuts p.val p.isLt))
      (intervalHi_le (I.familySize f) cuts p.val p.isLt)).2.2
  exact hf f _ z (hkey.symm.trans hz)

theorem ownerFamilyKeys_decrease (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerFamilyKeysFeasible D cert hmst I st)
    (a : Fin I.A) (candidate : WithTop ℝ)
    (hcandidate : ∀ z : ℝ, candidate = (z : WithTop ℝ) →
      ∃ u, u ∈ atomOf D cert (I.rep a) ∧ J_aux D cert u ≤ z) :
    OwnerFamilyKeysFeasible D cert hmst I
      {st with
        familyKeys := Function.update st.familyKeys (I.familyOf a)
          (Function.update (st.familyKeys (I.familyOf a)) (I.familyPos a)
            (min (st.familyKeys (I.familyOf a) (I.familyPos a)) candidate))} := by
  intro f p z hz
  dsimp only at hz
  by_cases hfa : f = I.familyOf a
  · subst f
    simp only [Function.update_self] at hz
    by_cases hpa : p = I.familyPos a
    · subst p
      simp only [Function.update_self] at hz
      rw [min_def] at hz
      split_ifs at hz with hmin
      · exact hf _ _ z hz
      · simpa only [I.familyPos_spec] using hcandidate z hz
    · rw [Function.update_of_ne hpa] at hz
      exact hf _ _ z hz
  · rw [Function.update_of_ne hfa] at hz
    exact hf _ _ z hz

/-- Actual native posting preserves the family key witness invariant. New finite
keys are obtained from the local evaluator's real SFM minimum after the decrease. -/
theorem ownerPostPending_familyKeysFeasible (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hkeys : OwnerFamilyKeysFeasible D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hlabels : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hvbound : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤ (value : WithTop ℝ)) :
    OwnerFamilyKeysFeasible D cert hmst I (ownerPostPending D cert hmst I v value st).val := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_val', Comp.emit_val]
    cases hslot : st.localState (I.atomOfVertex v hv) with
    | none => exact hkeys
    | some localSt =>
      simp only [Comp.bind_val', Comp.emit_val]
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      let st1 : OwnerSchedulerState D cert hmst I :=
        {st with localState := Function.update st.localState a (some localSt')}
      have hkeys1 : OwnerFamilyKeysFeasible D cert hmst I st1 := hkeys
      obtain ⟨cuts, ghost, hs, hg⟩ := hstruct a localSt hslot
      have hs' : StructInv (I.bundle a).onh cuts localSt' (fun _ => False) :=
        (decreaseLeaf_spec hs _ _).1
      have hbound : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
          ((I.bundle a).cap.D.proj (I.native v hv)) ≤ (value : WithTop ℝ) := by
        simpa only [a, I.native_proj] using hvbound
      have hl' : LabelsFeasible [(auxRoot D cert,0)] localSt' :=
        decreaseLeaf_labelsFeasible (hlabels a localSt hslot) _ _ hbound
      let candidate := (splitFindminSFM.findMin localSt'.sfm
        (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)).val.key
      have hcand : ∀ z : ℝ, candidate = (z : WithTop ℝ) →
          ∃ u, u ∈ atomOf D cert (I.rep a) ∧ J_aux D cert u ≤ z := by
        intro z hz
        obtain ⟨x,hx⟩ := ownerLocal_minimum_witness D cert hmst I a localSt' cuts hs' hl' z hz
        refine ⟨(I.bundle a).cap.D.proj x, ownerIndex_local_proj_mem D cert hmst I a x, ?_⟩
        rw [ownerRoot_targetDist D cert] at hx
        exact WithTop.coe_le_coe.mp hx
      cases hreg : st.registered a
      · simp only [hreg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hkeys1
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val, KeyEntry.compWithTopMin_val]
          exact ownerFamilyKeys_decrease D cert hmst I st1 hkeys1 a candidate hcand
      · exact hkeys1
  · exact hkeys

theorem ownerPostOfferList_familyKeysFeasible (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hkeys : OwnerFamilyKeysFeasible D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hlabels : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hoff : ∀ v d, (v,d) ∈ offers →
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤ (d : WithTop ℝ)) :
    OwnerFamilyKeysFeasible D cert hmst I (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hkeys
  | cons offer rest ih =>
    have hb := hoff offer.1 offer.2 (List.mem_cons_self ..)
    exact ih _ (ownerPostPending_familyKeysFeasible D cert hmst I _ _ st hkeys hstruct hlabels hb)
      (ownerPostPending_localStructural D cert hmst I _ _ st hstruct)
      (ownerPostPending_labelsFeasible D cert hmst I _ _ _ st hlabels hb)
      (fun v d hm => hoff v d (List.mem_cons_of_mem _ hm))

theorem ownerInitializeLocals_familyKeys_eq (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeLocals D cert hmst I as st).val.familyKeys = st.familyKeys := by
  induction as generalizing st with
  | nil => rfl
  | cons a rest ih => exact ih _

theorem ownerInitializeFamilies_familyKeys_eq (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeFamilies D cert hmst I fs st).val.familyKeys = st.familyKeys := by
  induction fs generalizing st with
  | nil => rfl
  | cons f rest ih => exact ih _

theorem ownerSeedUpperBounds_familyKeysFeasible (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hk : OwnerFamilyKeysFeasible D cert hmst I st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st) :
    OwnerFamilyKeysFeasible D cert hmst I (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hk
  | cons v rest ih =>
    have hb : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v ≤
        (I.exitIndex.upper v : WithTop ℝ) := by
      rw [I.exitIndex.upper_eq, ownerRoot_targetDist D cert]
      exact WithTop.coe_le_coe.mpr (J_aux_sandwich D cert hmst v).2.1
    exact ih _ (ownerPostPending_familyKeysFeasible D cert hmst I _ _ st hk hs hf hb)
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)
      (ownerPostPending_labelsFeasible D cert hmst I _ _ _ st hf hb)

theorem ownerSeedRootEdges_familyKeysFeasible (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m))
    (hes : ∀ e ∈ es, e ∈ (auxGraph D cert).adj (auxRoot D cert))
    (st : OwnerSchedulerState D cert hmst I)
    (hk : OwnerFamilyKeysFeasible D cert hmst I st)
    (hs : OwnerLocalStructural D cert hmst I st)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st) :
    OwnerFamilyKeysFeasible D cert hmst I (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hk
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
      (ownerPostPending_familyKeysFeasible D cert hmst I _ _ st hk hs hf hb')
      (ownerPostPending_localStructural D cert hmst I _ _ st hs)
      (ownerPostPending_labelsFeasible D cert hmst I _ _ _ st hf hb')

/-- The actual allocation and seed scans establish genuine physical witnesses
for every finite family key before processing any marker activation. -/
theorem ownerInitialize_familyKeysFeasible (I : OwnerSchedulerIndex D cert hmst) :
    OwnerFamilyKeysFeasible D cert hmst I (ownerInitialize D cert hmst I).val := by
  let st0 := ownerEmptyState D cert hmst I
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A) st0).val
  let st2 := (ownerInitializeFamilies D cert hmst I (List.finRange I.F) st1).val
  have he : OwnerLocalStructural D cert hmst I st0 := by
    intro a localSt h; cases h
  have hle : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st0 := by
    intro a localSt h; cases h
  have hs : OwnerLocalStructural D cert hmst I st2 :=
    ownerInitializeFamilies_localStructural D cert hmst I _ _
      (ownerInitializeLocals_localStructural D cert hmst I _ _ he)
  have hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st2 :=
    ownerInitializeFamilies_labelsFeasible D cert hmst I _ _ _
      (ownerInitializeLocals_labelsFeasible D cert hmst I _ _ _ hle)
  have hk : OwnerFamilyKeysFeasible D cert hmst I st2 := by
    intro f p z hz
    change st2.familyKeys f p = (z : WithTop ℝ) at hz
    dsimp only [st2] at hz
    rw [ownerInitializeFamilies_familyKeys_eq] at hz
    dsimp only [st1] at hz
    rw [ownerInitializeLocals_familyKeys_eq] at hz
    cases hz
  exact ownerSeedRootEdges_familyKeysFeasible D cert hmst I _ (fun _ h => h) _
    (ownerSeedUpperBounds_familyKeysFeasible D cert hmst I _ st2 hk hs hf)
    (ownerSeedUpperBounds_localStructural D cert hmst I _ st2 hs)
    (ownerSeedUpperBounds_labelsFeasible D cert hmst I _ st2 hf)

end SSSP.Auxiliary
