import SSSP.Outer.OuterGridStages

/-! **Lemma 8.4 (grid part)**: the traced construction of all grid inputs of the outer
hierarchy from the returned attachment thresholds `θ`: per-block minimizers, scales and
counts, witnessed `B_0` sweeps and compressed names, median-pruned alignment, supports, the
merged global grid, per-name ranges and per-block cutoffs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem compressedName_pos_of_used (idx : Fin cert.dict.length)
    (hne : (macroEdgesWithIdx D cert hmst idx).Nonempty) : 0 < compressedName D cert hmst idx := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨hm, hidx⟩ := (Finset.mem_filter.mp he).2
  have := (outerMacroName_bounds D cert hmst e hm).1
  unfold outerMacroName at this
  rwa [hidx] at this

/-- Facts about the stored block-name entries. -/
theorem outerEntry_facts (th : AugState D cert hmst → WithTop ℝ) (hth : th = augTheta D cert hmst)
    (thetaT : Fin ((outerRadialParams D cert hmst).numBlocks + 1) →
      WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst))))
    (hthetaT : thetaT = (buildOuterThetaArgmin D cert hmst th).val)
    (names : Fin cert.dict.length → Option ℝ) (hnames : names = (buildOuterNameTable D cert hmst).val)
    (entry : Fin (outerRadialParams D cert hmst).numBlocks → Option (Fin cert.dict.length × ℝ))
    (hentry : ∀ B, OuterBlockNameEntry D cert hmst thetaT B (entry B)) :
    (∀ B, (entry B).isSome = outerHasAtt thetaT B) ∧
    (∀ B idx a, entry B = some (idx, a) → names idx = some a) ∧
    (∀ B idx a, entry B = some (idx, a) →
      (macroEdgesWithIdx D cert hmst idx).Nonempty ∧ compressedName D cert hmst idx = a ∧ 0 < a ∧
      ∀ th' : ℝ, augTheta D cert hmst (.ord (outerMinState D cert hmst thetaT B)) = (th' : WithTop ℝ) →
        a ≤ th' ∧ th' < outerF D cert * a) := by
  have hsome : ∀ B idx a, entry B = some (idx, a) → outerHasAtt thetaT B = true := by
    intro B idx a he
    by_contra hne
    have := (hentry B).2 (by simpa using hne)
    rw [he] at this; cases this
  have hdata : ∀ B idx a, entry B = some (idx, a) →
      (macroEdgesWithIdx D cert hmst idx).Nonempty ∧ compressedName D cert hmst idx = a ∧ 0 < a ∧
      ∀ th' : ℝ, augTheta D cert hmst (.ord (outerMinState D cert hmst thetaT B)) = (th' : WithTop ℝ) →
        a ≤ th' ∧ th' < outerF D cert * a := by
    intro B idx a he
    obtain ⟨idx', a', he', hne, hc, hpos, hb⟩ := (hentry B).1 (hsome B idx a he)
    rw [he] at he'
    simp only [Option.some.injEq, Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨hne, hc, hpos, hb⟩
  refine ⟨fun B => ?_, fun B idx a he => ?_, hdata⟩
  · cases hB : outerHasAtt thetaT B
    · rw [(hentry B).2 hB]; rfl
    · obtain ⟨idx, a, he, _⟩ := (hentry B).1 hB
      rw [he]; rfl
  · obtain ⟨hne, hc, _, _⟩ := hdata B idx a he
    rw [hnames, buildOuterNameTable_eq, if_pos hne, hc]

/-- Retain the support catalogue and its computed per-name ranges, together
with the public grid inputs. Later event classification consumes these returned
arrays rather than recomputing or guessing a search window. -/
structure OuterGridPreparation where
  inputs : OuterGridInputs D cert hmst
  entry : Fin (outerRadialParams D cert hmst).numBlocks → Option (Fin cert.dict.length × ℝ)
  scale : Fin (outerRadialParams D cert hmst).numBlocks → ℝ
  names : Fin cert.dict.length → Option ℝ
  support : OuterSupportGrid D cert inputs.aligned entry scale names
  ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert support.grid support.lo names idx r}
  grid_eq : inputs.grid = support.grid
  entry_value : ∀ B idx a, entry B = some (idx, a) → inputs.name B = a
  entry_name : ∀ B idx a, entry B = some (idx, a) → names idx = some a
  scale_eq : ∀ B, scale B = outerBlockScale D cert hmst B
  aligned_entry : ∀ B, inputs.aligned B = true → (entry B).isSome = true
  aligned_lower : ∀ B idx a, inputs.aligned B = true → entry B = some (idx, a) →
    ∃ l, support.lo idx = some l ∧ names idx = some a ∧ 0 < l ∧ l ≤ a ∧ l ≤ scale B
  incoming : Fin (augNumBlocks D cert hmst) → WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m)
  outgoing : Fin (augNumBlocks D cert hmst) → WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m)
  incoming_eq : incoming = (buildOuterIncomingWitnesses D cert hmst).val
  outgoing_eq : outgoing = (buildOuterOutgoingWitnesses D cert hmst).val
  names_eq : names = (buildOuterNameTable D cert hmst).val
  name_lower : ∀ idx a, names idx = some a → ∃ l, support.lo idx = some l ∧ 0 < l ∧ l ≤ a
  minimum : Fin (outerRadialParams D cert hmst).numBlocks →
    WitnessedMinimum (Fin (Fintype.card (AugState D cert hmst)))
  minimum_present : ∀ B, (minimum B).isSome = (entry B).isSome
  minimum_theta : ∀ B w i, minimum B = some (w, i) →
    augTheta D cert hmst ((outerStateEquiv D cert hmst).symm i) = (w : WithTop ℝ)
  minimum_supported : ∀ B w i idx a, minimum B = some (w, i) → entry B = some (idx, a) →
    ∃ l, support.lo idx = some l ∧ names idx = some a ∧ l ≤ w ∧ w ≤ outerF D cert ^ 3 * a

/-- Assemble the traced grid inputs of Lemma 8.4 from the returned thresholds `θ`. -/
noncomputable def buildOuterGridPreparation (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) : Comp (OuterGridPreparation D cert hmst) :=
  Comp.bind (certifyComp (buildOuterThetaArgmin D cert hmst th)) fun thetaT =>
  Comp.bind (certifyComp (buildOuterScaleArgmin D cert hmst)) fun scaleT =>
  Comp.bind (certifyComp (buildOuterBlockCounts D cert hmst)) fun counts =>
  Comp.bind (certifyComp (buildOuterIncomingWitnesses D cert hmst)) fun inc =>
  Comp.bind (certifyComp (buildOuterOutgoingWitnesses D cert hmst)) fun out =>
  Comp.bind (certifyComp (buildOuterNameTable D cert hmst)) fun names =>
  Comp.bind (buildOuterBlockNames D cert hmst th hth thetaT.val thetaT.property inc.val out.val inc.property
      out.property names.val names.property) fun entries =>
  Comp.bind (certifyComp (buildOuterAlignment D cert counts.val scaleT.val (fun B => (entries B).val)
      names.val)) fun align =>
    have hF := outerEntry_facts D cert hmst th hth thetaT.val thetaT.property names.val names.property
      (fun B => (entries B).val) (fun B => (entries B).property)
    have hal := fun B => buildOuterAlignment_aligned D cert counts.val scaleT.val
      (fun B => (entries B).val) names.val hF.2.1 B
    have halign : ∀ B, align.val.aligned B = true ↔
        2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
          outerHasAtt thetaT.val B = true ∧
          outerEntryName (entries B).val ≤ outerF D cert ^ 2 * outerBlockScale D cert hmst B := by
      intro B
      rw [align.property, hal B, counts.property, buildOuterBlockCounts_eq, scaleT.property,
        outerScaleOf_eq, hF.1 B]
    have hscaleEq : ∀ B, outerScaleOf scaleT.val B = outerBlockScale D cert hmst B := by
      intro B; rw [scaleT.property, outerScaleOf_eq]
    have hmin : ∀ B, outerHasAtt thetaT.val B = true →
        (outerRadialParams D cert hmst).blockOf (outerMinState D cert hmst thetaT.val B) = B ∧
        ∀ z, (outerRadialParams D cert hmst).blockOf z = B →
          augTheta D cert hmst (.ord (outerMinState D cert hmst thetaT.val B)) ≤ augTheta D cert hmst (.ord z) := by
      intro B hB; rw [thetaT.property] at hB ⊢; exact outerMinState_spec D cert hmst th hth B hB
    have hatt : ∀ B, outerHasAtt thetaT.val B = true ↔
        ∃ z : StateVertex (outerRadialParams D cert hmst),
          (outerRadialParams D cert hmst).blockOf z = B ∧ augTheta D cert hmst (.ord z) < ⊤ := by
      intro B; rw [thetaT.property]; exact outerHasAtt_iff D cert hmst th hth B
    have H : OuterSupportInputs D cert align.val.aligned (fun B => (entries B).val)
        (outerScaleOf scaleT.val) names.val := by
      refine ⟨fun idx a ha => ?_, hF.2.1, fun B hB => ?_, fun B idx a hB he => ?_⟩
      · rw [names.property, buildOuterNameTable_eq] at ha
        split_ifs at ha with hne
        · cases ha; exact compressedName_pos_of_used D cert hmst idx hne
      · rw [hF.1 B]; exact ((halign B).mp hB).2.1
      · obtain ⟨hns, hB', hle⟩ := (halign B).mp hB
        have hname : outerEntryName (entries B).val = a := by
          have he' : (entries B).val = some (idx, a) := he
          rw [he']; rfl
        rw [hname] at hle
        obtain ⟨_, _, _, hbnd⟩ := hF.2.2 B idx a he
        rw [hscaleEq]
        refine ⟨outerBlockScale_pos D cert hmst hns, hle, ?_⟩
        -- `s_U ≤ r(z_U) ≤ θ(z_U) < F a ≤ F^3 a`
        obtain ⟨z0, hz0B, hz0lt⟩ := (hatt B).mp hB'
        have hzlt : augTheta D cert hmst (.ord (outerMinState D cert hmst thetaT.val B)) < ⊤ :=
          lt_of_le_of_lt ((hmin B hB').2 z0 hz0B) hz0lt
        obtain ⟨th', hth'⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hzlt)
        obtain ⟨_, hlt⟩ := hbnd th' hth'.symm
        obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt
          ((outer_bottleneck D cert hmst (.ord (outerMinState D cert hmst thetaT.val B))).1.mpr hzlt))
        have hr := ((outer_bottleneck D cert hmst (.ord (outerMinState D cert hmst thetaT.val B))).2
          b0 th' hb0.symm hth'.symm).1
        have hs := outerBlockScale_le D cert hmst (hmin B hB').1
        have hF1 := outerF_ge_one D cert
        have hapos : 0 < a := (hF.2.2 B idx a he).2.2.1
        have hF3 : outerF D cert ≤ outerF D cert ^ 3 := by nlinarith
        have : outerF D cert * a ≤ outerF D cert ^ 3 * a := mul_le_mul_of_nonneg_right hF3 (le_of_lt hapos)
        change outerBlockScale D cert hmst B ≤ _
        have hr' : D.r ((outerRadialParams D cert hmst).statePhys (outerMinState D cert hmst thetaT.val B)) ≤ th' := hr
        linarith
    Comp.bind (buildOuterSupportGrid D cert align.val.aligned (fun B => (entries B).val)
        (outerScaleOf scaleT.val) names.val H) fun S =>
    Comp.bind (buildOuterNameRanges D cert H S) fun ranges =>
    Comp.bind (buildOuterCutoffs D cert H S ranges) fun cutoffs =>
      let inputs : OuterGridInputs D cert hmst :=
        { hasAtt := outerHasAtt thetaT.val
          hasAtt_iff := hatt
          minState := outerMinState D cert hmst thetaT.val
          minState_spec := hmin
          name := fun B => outerEntryName (entries B).val
          name_spec := fun B hB => by
            obtain ⟨⟨idx, a⟩, he⟩ := Option.isSome_iff_exists.mp (by rw [hF.1 B]; exact hB)
            obtain ⟨hne, hc, hpos, hbnd⟩ := hF.2.2 B idx a he
            have hname : outerEntryName (entries B).val = a := by
              have he' : (entries B).val = some (idx, a) := he
              rw [he']; rfl
            rw [hname]
            exact ⟨⟨idx, hne, hc⟩, hpos, hbnd⟩
          aligned := align.val.aligned
          aligned_iff := halign
          grid := S.grid
          cover_corridor := fun e he => by
            have hmem : (G.w e, G.w e) ∈ S.supports := by
              rw [S.supports_eq]
              apply List.mem_append_left
              exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩, rfl⟩
            exact S.covers _ hmem _ (le_refl _) (le_refl _)
          cover_name := fun idx hne x hx1 hx2 => by
            have hna : names.val idx = some (compressedName D cert hmst idx) := by
              rw [names.property, buildOuterNameTable_eq, if_pos hne]
            obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
              ((lowerOuterSupports_props D cert H idx).1 (by rw [hna]; rfl))
            obtain ⟨a', ha', hlpos, hla, _, _⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
            rw [hna] at ha'; cases ha'
            rw [← S.lo_eq] at hl
            have hmem : (l, outerF D cert ^ 3 * compressedName D cert hmst idx) ∈ S.supports := by
              rw [S.supports_eq]
              apply List.mem_append_right
              exact List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [nameSupportSpec, hl, hna]⟩
            have hF1 := outerF_ge_one D cert
            have hcpos := compressedName_pos_of_used D cert hmst idx hne
            have hF3 : outerF D cert ≤ outerF D cert ^ 3 := by nlinarith
            exact S.covers _ hmem x (hla.trans hx1)
              (hx2.trans (mul_le_mul_of_nonneg_right hF3 (le_of_lt hcpos)))
          cover_aligned := fun B hB x hx1 hx2 => by
            obtain ⟨⟨idx, a⟩, he⟩ := Option.isSome_iff_exists.mp (H.aligned_entry B hB)
            have hname : outerEntryName (entries B).val = a := by
              have he' : (entries B).val = some (idx, a) := he
              rw [he']; rfl
            rw [hname] at hx1 hx2
            have hna := hF.2.1 B idx a he
            obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
              ((lowerOuterSupports_props D cert H idx).1 (by rw [hna]; rfl))
            obtain ⟨a', ha', _, hla, _, hlB⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
            rw [hna] at ha'; cases ha'
            have halname : outerAlignedName align.val.aligned (fun B => (entries B).val) B = some idx := by
              simp [outerAlignedName, hB, he]
            have hls : l ≤ outerBlockScale D cert hmst B := by
              rw [← hscaleEq]; exact hlB B halname
            rw [← S.lo_eq] at hl
            have hmem : (l, outerF D cert ^ 3 * a) ∈ S.supports := by
              rw [S.supports_eq]
              apply List.mem_append_right
              exact List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, by simp [nameSupportSpec, hl, hna]⟩
            exact S.covers _ hmem x ((le_min hla hls).trans hx1) hx2
          cutoff := fun B => (cutoffs B).val
          cutoff_aligned := fun B hB => by
            obtain ⟨j, hj, h1, h2⟩ := (cutoffs B).property.1 hB
            rw [hscaleEq] at h1 h2
            exact ⟨j, hj, h1, h2⟩
          cutoff_notAligned := fun B hB => by
            rw [(cutoffs B).property.2 hB, hscaleEq] }

      Comp.pure {
        inputs := inputs
        entry := fun B => (entries B).val
        scale := outerScaleOf scaleT.val
        names := names.val
        support := S
        ranges := ranges
        grid_eq := rfl
        entry_value := fun B idx a he => by
          change outerEntryName (entries B).val = a
          rw [he]; rfl
        entry_name := hF.2.1
        scale_eq := hscaleEq
        aligned_entry := H.aligned_entry
        aligned_lower := fun B idx a haligned he => by
          have ha := hF.2.1 B idx a he
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
            ((lowerOuterSupports_props D cert H idx).1 (by rw [ha]; rfl))
          obtain ⟨a', ha', hlpos, hla, _, hlB⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
          rw [ha] at ha'; cases ha'
          have hnamed : outerAlignedName align.val.aligned (fun B => (entries B).val) B = some idx := by
            have haligned' : align.val.aligned B = true := haligned
            simp [outerAlignedName, haligned', he]
          have hls := hlB B hnamed
          rw [← S.lo_eq] at hl
          exact ⟨l, hl, ha, hlpos, hla, hls⟩
        incoming := inc.val
        outgoing := out.val
        incoming_eq := inc.property
        outgoing_eq := out.property
        names_eq := names.property
        name_lower := fun idx a ha => by
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
            ((lowerOuterSupports_props D cert H idx).1 (by rw [ha]; rfl))
          obtain ⟨a', ha', hlpos, hla, _, _⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
          rw [ha] at ha'; cases ha'
          rw [← S.lo_eq] at hl
          exact ⟨l, hl, hlpos, hla⟩
        minimum := fun B => thetaT.val B.castSucc
        minimum_present := fun B => (hF.1 B).symm
        minimum_theta := fun B w i hi => by
          have hi' : (buildOuterThetaArgmin D cert hmst th).val B.castSucc = some (w, i) := by
            rw [← thetaT.property]; exact hi
          obtain ⟨z, hz, _, hw, _⟩ := outerThetaArgmin_some D cert hmst th hth B w i hi'
          rw [hz]; exact hw
        minimum_supported := fun B w i idx a hi he => by
          have hi' : (buildOuterThetaArgmin D cert hmst th).val B.castSucc = some (w, i) := by
            rw [← thetaT.property]; exact hi
          have htheta := (outerMinState_theta D cert hmst th hth B w i hi').2
          rw [← thetaT.property] at htheta
          obtain ⟨_, _, hpos, hb⟩ := hF.2.2 B idx a he
          obtain ⟨haw, hwa⟩ := hb w htheta
          have hname := hF.2.1 B idx a he
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
            ((lowerOuterSupports_props D cert H idx).1 (by rw [hname]; rfl))
          obtain ⟨a', ha', _, hla, _, _⟩ := (lowerOuterSupports_props D cert H idx).2 l hl
          rw [hname] at ha'; cases ha'
          rw [← S.lo_eq] at hl
          have hFge := outerF_ge_two D cert
          have hFcube : outerF D cert ≤ outerF D cert ^ 3 := by nlinarith
          exact ⟨l, hl, hname, hla.trans haw,
            hwa.le.trans (mul_le_mul_of_nonneg_right hFcube hpos.le)⟩ }

/-- Compatibility projection. Its trace is exactly that of the richer grid
preparation; no stage is rerun or discarded from the accounting. -/
noncomputable def buildOuterGridInputs (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) : Comp (OuterGridInputs D cert hmst) :=
  Comp.map OuterGridPreparation.inputs (buildOuterGridPreparation D cert hmst th hth)

@[simp] theorem buildOuterGridInputs_preparation_cost (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) :
    (buildOuterGridInputs D cert hmst th hth).cost =
      (buildOuterGridPreparation D cert hmst th hth).cost := rfl

end SSSP.Outer
