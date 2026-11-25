import SSSP.Auxiliary.OwnerSchedulerInvariants
import SSSP.Evaluation.SlotCorrectness

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Physical feasibility is a proof-only invariant; the runtime does not read
source distances or a completed solution array. -/
def OwnerLabelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a localSt, st.localState a = some localSt → LabelsFeasible sources localSt

theorem ownerLabelsFeasible_local_update (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (h : OwnerLabelsFeasible D cert hmst I sources st)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a)
    (hf : LabelsFeasible sources localSt) :
    OwnerLabelsFeasible D cert hmst I sources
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
theorem ownerPostPending_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I sources st)
    (hvbound : targetDist (auxGraph D cert).toMultigraph sources v ≤ (value : WithTop ℝ)) :
    OwnerLabelsFeasible D cert hmst I sources (ownerPostPending D cert hmst I v value st).val := by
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
      have hlocal : LabelsFeasible sources localSt' :=
        decreaseLeaf_labelsFeasible (hf a localSt hs) _ _ hv'
      have hnew := ownerLabelsFeasible_local_update D cert hmst I sources st hf a localSt' hlocal
      cases hg : st.registered a
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        cases hfm : st.familySFM (I.familyOf a) with
        | none => exact hnew
        | some fm =>
          simp only [Comp.bind_val', Comp.emitN_val]
          exact hnew
      · exact hnew
  · exact hf

theorem ownerPostOfferList_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (offers : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I sources st)
    (hoff : ∀ v d, (v,d) ∈ offers →
      targetDist (auxGraph D cert).toMultigraph sources v ≤ (d : WithTop ℝ)) :
    OwnerLabelsFeasible D cert hmst I sources
      (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact hf
  | cons offer rest ih =>
    exact ih _ (ownerPostPending_labelsFeasible D cert hmst I sources _ _ st hf
      (hoff offer.1 offer.2 (List.mem_cons_self ..)))
      (fun v d h => hoff v d (List.mem_cons_of_mem _ h))

theorem ownerInitializeLocals_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (as : List (Fin I.A))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I sources st) :
    OwnerLabelsFeasible D cert hmst I sources
      (ownerInitializeLocals D cert hmst I as st).val := by
  induction as generalizing st with
  | nil => exact hf
  | cons a rest ih =>
    have hlocal := initEvalState_feasible (I.bundle a).onh (I.localN_pos a)
      sources (fun _ => ⊤) (fun _ => le_top)
    exact ih _ (ownerLabelsFeasible_local_update D cert hmst I sources st hf a _
      ⟨hlocal.tent_feas, hlocal.emit_feas⟩)

theorem ownerInitializeFamilies_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (fs : List (Fin I.F))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I sources st) :
    OwnerLabelsFeasible D cert hmst I sources
      (ownerInitializeFamilies D cert hmst I fs st).val := by
  have h := (ownerInitializeFamilies_slots D cert hmst I fs st).2.2
  intro a localSt hs
  rw [h] at hs
  exact hf a localSt hs

/-- Retained external exits remain physical upper bounds: their runtime value is
an emitted label plus one genuine auxiliary edge weight. -/
theorem checkOwnerExit_offer_feasible (I : OwnerExitIndex D cert)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (u : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m) (z : ℝ)
    (he : e ∈ (auxGraph D cert).adj u)
    (hz : targetDist (auxGraph D cert).toMultigraph sources u ≤ (z : WithTop ℝ))
    (v : Fin (auxGraph D cert).n) (value : ℝ)
    (h : (checkOwnerExit D cert I u e z).val = some (v,value)) :
    targetDist (auxGraph D cert).toMultigraph sources v ≤ (value : WithTop ℝ) := by
  classical
  rw [checkOwnerExit_val D cert I u e z he] at h
  split_ifs at h with hretain
  · cases h
    have hstep := ownerExitHead_step D cert he
    have hedge := (auxGraph D cert).toMultigraph.dist_le_walk
      (.cons e hstep (.nil (ownerExitHead D cert u e)))
    have hedge' : (auxGraph D cert).toMultigraph.dist u (ownerExitHead D cert u e) ≤
        ((auxGraph D cert).w e : WithTop ℝ) := by simpa [Multigraph.Walk.len] using hedge
    exact (targetDist_le_add_dist (auxGraph D cert).toMultigraph sources u _).trans
      ((add_le_add hz hedge').trans (by rw [WithTop.coe_add]))

theorem scanOwnerExits_offers_feasible (I : OwnerExitIndex D cert)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (u : Fin (auxGraph D cert).n) (z : ℝ)
    (hz : targetDist (auxGraph D cert).toMultigraph sources u ≤ (z : WithTop ℝ))
    (es : List (Fin (auxGraph D cert).m))
    (hes : ∀ e ∈ es, e ∈ (auxGraph D cert).adj u)
    (offers : List (Fin (auxGraph D cert).n × ℝ))
    (hoff : ∀ v d, (v,d) ∈ offers →
      targetDist (auxGraph D cert).toMultigraph sources v ≤ (d : WithTop ℝ)) :
    ∀ v d, (v,d) ∈ (scanOwnerExits D cert I u z es offers).val →
      targetDist (auxGraph D cert).toMultigraph sources v ≤ (d : WithTop ℝ) := by
  induction es generalizing offers with
  | nil => exact hoff
  | cons e rest ih =>
    simp only [scanOwnerExits, Comp.bind_val']
    cases hc : (checkOwnerExit D cert I u e z).val with
    | none => exact ih (fun e he => hes e (List.mem_cons_of_mem _ he)) offers hoff
    | some p =>
      simp only [Comp.bind_val', Comp.emit_val]
      apply ih (fun e he => hes e (List.mem_cons_of_mem _ he)) (p :: offers)
      intro v d hm
      rcases List.mem_cons.mp hm with hp | hp
      · cases hp
        exact checkOwnerExit_offer_feasible D cert I sources u e z
          (hes e (List.mem_cons_self ..)) hz v d hc
      · exact hoff v d hp

/-- Consuming a genuine feasible emission log cannot introduce an underestimated
pending label, regardless of which retained exits pass their runtime filters. -/
theorem ownerProcessEmissionLog_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (a : Fin I.A)
    (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I sources st)
    (hevents : ∀ x d, (x,d) ∈ events →
      targetDist (auxGraph D cert).toMultigraph sources ((I.bundle a).cap.D.proj x) ≤ (d : WithTop ℝ)) :
    OwnerLabelsFeasible D cert hmst I sources
      (ownerProcessEmissionLog D cert hmst I a events st).val := by
  induction events generalizing st with
  | nil => exact hf
  | cons event rest ih =>
    rcases event with ⟨x,d⟩
    have hoff := scanOwnerExits_offers_feasible D cert I.exitIndex sources
      ((I.bundle a).cap.D.proj x) d (hevents x d (List.mem_cons_self ..))
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x))
      (fun _ he => he) [] (by intro v z hz; cases hz)
    exact ih _ (ownerPostOfferList_labelsFeasible D cert hmst I sources _ st hf hoff)
      (fun x d hx => hevents x d (List.mem_cons_of_mem _ hx))

theorem ownerExtractCopies_feasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ)) (a : Fin I.A)
    (localSt : OwnerLocalState D cert hmst I a) (hf : LabelsFeasible sources localSt)
    (xs : List (Fin (I.bundle a).cap.D.N))
    (arr : Fin (auxGraph D cert).n → WithTop ℝ)
    (ha : ∀ v, targetDist (auxGraph D cert).toMultigraph sources v ≤ arr v) :
    ∀ v, targetDist (auxGraph D cert).toMultigraph sources v ≤
      (ownerExtractCopies D cert hmst I a localSt xs arr).val v := by
  induction xs generalizing arr with
  | nil => exact ha
  | cons x rest ih =>
    simp only [ownerExtractCopies, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      KeyEntry.compWithTopMin_val]
    apply ih
    intro v
    by_cases hv : v = (I.bundle a).cap.D.proj x
    · subst v
      rw [Function.update_self]
      exact le_min (ha _) (hf.2 x)
    · rw [Function.update_of_ne hv]
      exact ha v

theorem ownerExtractAtoms_feasible (I : OwnerSchedulerIndex D cert hmst)
    (sources : List (Fin (auxGraph D cert).n × ℝ))
    (st : OwnerSchedulerState D cert hmst I) (hf : OwnerLabelsFeasible D cert hmst I sources st)
    (as : List (Fin I.A)) (arr : Fin (auxGraph D cert).n → WithTop ℝ)
    (ha : ∀ v, targetDist (auxGraph D cert).toMultigraph sources v ≤ arr v) :
    ∀ v, targetDist (auxGraph D cert).toMultigraph sources v ≤
      (ownerExtractAtoms D cert hmst I st as arr).val v := by
  induction as generalizing arr with
  | nil => exact ha
  | cons a rest ih =>
    simp only [ownerExtractAtoms, Comp.bind_val', Comp.emit_val]
    cases hs : st.localState a with
    | none => exact ih arr ha
    | some localSt =>
      simp only [Comp.bind_val']
      exact ih _ (ownerExtractCopies_feasible D cert hmst I sources a localSt (hf a localSt hs) _ arr ha)

/-- The runtime family gap array measures the genuine owner-tree distance of
consecutive indexed atoms, rather than an arbitrary supplied padding value. -/
theorem ownerIndex_gap_adjacent (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (i : ℕ) (hi : i + 1 < I.familySize f) :
    I.gap f i = D_T (auxMST D cert)
      (I.rep (I.familyOrder f ⟨i, by omega⟩))
      (I.rep (I.familyOrder f ⟨i+1, hi⟩)) := by
  rw [I.gap_eq]
  unfold familyGap
  dsimp only
  simp only [← I.familyOrder_reps f]
  simp only [List.length_map, List.length_finRange, hi, ↓reduceDIte,
    List.getElem_map, List.getElem_finRange]
  congr 3 <;> apply Fin.ext <;> rfl

/-- Each local state copy projects to a physical vertex of its indexed atom. -/
theorem ownerIndex_local_proj_mem (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (x : Fin (I.bundle a).cap.D.N) :
    (I.bundle a).cap.D.proj x ∈ atomOf D cert (I.rep a) := by
  rw [(I.bundle a).cap.proj_eq]
  exact atomVertProj_mem D cert (I.rep a) ((I.bundle a).cap.localProj x)

theorem ownerRoot_targetDist (v : Fin (auxGraph D cert).n) :
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] v =
      (J_aux D cert v : WithTop ℝ) := by
  rw [targetDist_single, (auxGraph D cert).toMultigraph.dist_comm]
  exact auxGraph_dist_root_eq_J_aux D cert v

/-- A feasible concrete local minimum certifies the padded boundary offer used
by registration. Its proof uses the atom's actual internal tree and auxiliary MST. -/
theorem ownerBoundary_offer_feasible (I : OwnerSchedulerIndex D cert hmst)
    (a b' : Fin I.A) (x : Fin (I.bundle a).cap.D.N) (z right : ℝ)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] (I.rep b') ≤
      (max right (z + I.diameter a + D_T (auxMST D cert) (I.rep a) (I.rep b')) : WithTop ℝ) := by
  rw [ownerRoot_targetDist D cert] at hz ⊢
  have hreal : J_aux D cert ((I.bundle a).cap.D.proj x) ≤ z := WithTop.coe_le_coe.mp hz
  have h := (supplemental_offer_feasible D cert
    (r_i := I.rep a) (r_j := I.rep b') (z := z) (b₀ := right)
    (ownerIndex_local_proj_mem D cert hmst I a x) hreal).1
  rw [I.diameter_eq]
  exact WithTop.coe_le_coe.mpr h

theorem ownerIndex_gap_left (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (pos : Fin (I.familySize f)) (hpos : 0 < pos.val) :
    I.gap f (pos.val - 1) = D_T (auxMST D cert)
      (I.rep (I.familyOrder f pos))
      (I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩)) := by
  have hlt : pos.val - 1 + 1 < I.familySize f := by omega
  have heq : (⟨pos.val - 1 + 1, hlt⟩ : Fin (I.familySize f)) = pos := by
    apply Fin.ext
    dsimp only
    omega
  rw [ownerIndex_gap_adjacent D cert hmst I f (pos.val - 1) hlt, heq, D_T_comm]

/-- The left padded offer sent by the actual registration routine is feasible. -/
theorem ownerBoundary_left_offer_feasible (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (pos : Fin (I.familySize f)) (hpos : 0 < pos.val)
    (x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N) (z right : ℝ)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      (I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩)) ≤
      (max right (z + I.diameter (I.familyOrder f pos) + I.gap f (pos.val - 1)) : WithTop ℝ) := by
  rw [ownerIndex_gap_left D cert hmst I f pos hpos]
  exact ownerBoundary_offer_feasible D cert hmst I _ _ x z right hz

theorem ownerBoundary_right_offer_feasible (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (pos : Fin (I.familySize f)) (hpos : pos.val + 1 < I.familySize f)
    (x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N) (z right : ℝ)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      (I.rep (I.familyOrder f ⟨pos.val + 1, hpos⟩)) ≤
      (max right (z + I.diameter (I.familyOrder f pos) + I.gap f pos.val) : WithTop ℝ) := by
  rw [ownerIndex_gap_adjacent D cert hmst I f pos.val hpos]
  exact ownerBoundary_offer_feasible D cert hmst I _ _ x z right hz

/-- Registration preserves physical label feasibility, including both actual
padded boundary offers, when its selected finite key has a genuine local witness. -/
theorem ownerRegisterAtom_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (x : Fin (I.bundle (I.familyOrder f pos)).cap.D.N)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle (I.familyOrder f pos)).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    { st with registered := Function.update st.registered a true
              deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ) }
  have hr1 : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st1 := hf
  obtain ⟨sfm, hsfm⟩ := hready.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1, h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  have hr2 : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st2 :=
    hr1
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : lo < pos.val then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val - 1, by omega⟩))
        (max right (z + I.diameter a + I.gap f (pos.val - 1))) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val + 1, h.2⟩))
        (max right (z + I.diameter a + I.gap f pos.val)) s
    else Comp.pure s
  have hleft : ∀ s, OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] s → OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] (leftStep s).val := by
    intro s hs
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_labelsFeasible D cert hmst I [(auxRoot D cert,0)] _ _ s hs
        (ownerBoundary_left_offer_feasible D cert hmst I f pos (by omega) x z right hz)
    · exact hs
  have hright : ∀ s, OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] s → OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] (rightStep s).val := by
    intro s hs
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_labelsFeasible D cert hmst I [(auxRoot D cert,0)] _ _ s hs
        (ownerBoundary_right_offer_feasible D cert hmst I f pos (by omega) x z right hz)
    · exact hs
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      Comp.realAdd_val, Comp.realMax_val, Comp.pure_val, st1, st2, sfm1, sfm2, a, leftStep, rightStep, hsfm]
    split_ifs <;> simp_all only [Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.pure_val]
  rw [heq]
  exact hright _ (hleft st2 hr2)


theorem ownerSeedUpperBounds_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st) :
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerSeedUpperBounds D cert hmst I vs st).val := by
  induction vs generalizing st with
  | nil => exact hf
  | cons v rest ih =>
    apply ih _ (ownerPostPending_labelsFeasible D cert hmst I [(auxRoot D cert,0)] _ _ st hf ?_)
    rw [I.exitIndex.upper_eq, ownerRoot_targetDist D cert]
    exact WithTop.coe_le_coe.mpr (J_aux_sandwich D cert hmst v).2.1

theorem ownerSeedRootEdges_labelsFeasible (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m))
    (hes : ∀ e ∈ es, e ∈ (auxGraph D cert).adj (auxRoot D cert))
    (st : OwnerSchedulerState D cert hmst I)
    (hf : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st) :
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerSeedRootEdges D cert hmst I es st).val := by
  induction es generalizing st with
  | nil => exact hf
  | cons e rest ih =>
    have hstep := ownerExitHead_step D cert (hes e (List.mem_cons_self ..))
    have hb : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        (ownerExitHead D cert (auxRoot D cert) e) ≤ ((auxGraph D cert).w e : WithTop ℝ) := by
      rw [targetDist_single]
      simpa [Multigraph.Walk.len] using (auxGraph D cert).toMultigraph.dist_le_walk
        (.cons e hstep (.nil (ownerExitHead D cert (auxRoot D cert) e)))
    simp only [ownerSeedRootEdges, Comp.bind_val', Comp.emitN_val, Comp.emit_val,
      decide_eq_true_eq]
    apply ih (fun e he => hes e (List.mem_cons_of_mem _ he))
    apply ownerPostPending_labelsFeasible D cert hmst I [(auxRoot D cert,0)] _ _ st hf
    by_cases hforward : (auxGraph D cert).u e = auxRoot D cert <;>
      simpa [ownerExitHead, hforward] using hb

/-- All concrete initial offers are physical upper bounds; allocation and root
edge scanning establish feasible persistent local labels before the first marker. -/
theorem ownerInitialize_labelsFeasible (I : OwnerSchedulerIndex D cert hmst) :
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] (ownerInitialize D cert hmst I).val := by
  have hempty : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerEmptyState D cert hmst I) := by
    intro a localSt h
    cases h
  exact ownerSeedRootEdges_labelsFeasible D cert hmst I _ (fun _ he => he) _
    (ownerSeedUpperBounds_labelsFeasible D cert hmst I _ _
      (ownerInitializeFamilies_labelsFeasible D cert hmst I _ _ _
        (ownerInitializeLocals_labelsFeasible D cert hmst I _ _ _ hempty)))

/-- An actual finite local SFM query has a genuine projected leaf witness.
This connects runtime key selection to the physical padding proof. -/
theorem ownerLocal_minimum_witness (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (localSt : OwnerLocalState D cert hmst I a) (cuts : Finset ℕ)
    (hs : StructInv (I.bundle a).onh cuts localSt (fun _ => False))
    (hf : LabelsFeasible [(auxRoot D cert,0)] localSt)
    (z : ℝ)
    (hz : (splitFindminSFM.findMin localSt.sfm
      (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)).val.key =
      (z : WithTop ℝ)) :
    ∃ x : Fin (I.bundle a).cap.D.N,
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        ((I.bundle a).cap.D.proj x) ≤ (z : WithTop ℝ) := by
  let p : Fin (I.bundle a).cap.D.N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩
  let key := (splitFindminSFM.findMin localSt.sfm p).val
  have hfm := (splitFindminSFM.findMin_spec localSt.sfm
    (fun p => localSt.tent ((I.bundle a).onh.posLeaf p)) cuts p hs.vc hs.sfm_valid).1
  have hkey : key.key = localSt.tent ((I.bundle a).onh.posLeaf key.idx) := by
    dsimp only [key]
    rw [hfm]
    exact (rangeMin_key_spec (fun p => localSt.tent ((I.bundle a).onh.posLeaf p))
      (lt_of_le_of_lt (intervalLo_le cuts p.val)
        (lt_intervalHi (I.bundle a).cap.D.N cuts p.val p.isLt))
      (intervalHi_le (I.bundle a).cap.D.N cuts p.val p.isLt)).2.2
  refine ⟨(I.bundle a).onh.posLeaf key.idx, ?_⟩
  have hb := hf.1 ((I.bundle a).onh.posLeaf key.idx)
  rw [← hkey] at hb
  exact hz ▸ hb

end SSSP.Auxiliary
