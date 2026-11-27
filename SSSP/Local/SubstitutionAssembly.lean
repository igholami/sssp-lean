import SSSP.Local.PartitionHierarchy

/-! # Lemma 5.15: traced structural assembly of the substituted hierarchy. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

section Substitution

/-- Pure structural assembly of `SubstitutedHierarchy PH` given the capped local hierarchy for each
atom part of `PH`. -/
@[irreducible] noncomputable def assembleSubstitution {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (cap : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → CappedAtomHierarchy (PH.atom p hp)) :
    { c : Comp (SubstitutedHierarchy PH) // c.cost ≤ 120 * D.M + 220 * D.N } := by
  classical
  have hparts_le : PH.numParts ≤ D.N := by
    simpa using Fintype.card_le_of_surjective PH.partOf PH.partOf_surj
  -- 1. Substituted state set `NewState` (cast-free sum of singleton parts and atom local states!):
  let AtomPart := { p : Fin PH.numParts // PH.isAtom p = true }
  let SingPart := { p : Fin PH.numParts // PH.isAtom p = false }
  let IntPH := { u : Fin PH.K // PH.isInternal u = true }
  let NewState := SingPart ⊕ (Σ p : AtomPart, Fin (cap p.1 p.2).D.N)
  -- Dense numbering of the new states: stored block offsets and owners over the parts.
  let szS : Fin PH.numParts → ℕ := partBlockSize PH.isAtom (fun p hp => (cap p hp).D.N)
  let packSRun := buildSigmaPacking szS
  let N' : ℕ := packSRun.val.total
  let eqvS : NewState ≃ Fin N' :=
    (partSigmaEquiv PH.isAtom (fun p hp => (cap p hp).D.N)).trans packSRun.val.equiv
  -- Stored representative of every singleton part.
  let SingState := { x : Fin D.N // PH.isAtom (PH.partOf x) = false }
  let singListRun := filterMapTraced (fun x : Fin D.N =>
    if h : PH.isAtom (PH.partOf x) = false then some (⟨x, h⟩ : SingState) else none) (List.finRange D.N)
  let repInit := initTableTraced PH.numParts (none : Option (Fin D.N))
  let repRun := scatterArray (fun y : SingState => PH.partOf y.1) (fun y => some y.1)
    singListRun.val repInit.val
  have hrep_spec : ∀ p x, repRun.val p = some x → PH.partOf x = p := by
    intro p x h
    rcases scatterArray_provenance (fun y : SingState => PH.partOf y.1) (fun y => some y.1)
      singListRun.val repInit.val p with h0 | ⟨y, _, hk, hv⟩
    · rw [h0] at h; cases h
    · rw [hv] at h; cases h; exact hk
  have hrep_some : ∀ p, PH.isAtom p = false → (repRun.val p).isSome := by
    intro p hp
    obtain ⟨x, hx⟩ := PH.partOf_surj p
    have hxs : PH.isAtom (PH.partOf x) = false := hx ▸ hp
    have hmem : (⟨x, hxs⟩ : SingState) ∈ singListRun.val := by
      change _ ∈ (filterMapTraced _ (List.finRange D.N)).val
      rw [filterMapTraced_val]
      simp only [List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨x, by simp [hxs]⟩
    have hnd : singListRun.val.Nodup := by
      change (filterMapTraced _ (List.finRange D.N)).val.Nodup
      rw [filterMapTraced_val]
      refine (List.nodup_finRange D.N).filterMap ?_
      intro a a' b ha ha'
      by_cases h1 : PH.isAtom (PH.partOf a) = false
      · by_cases h2 : PH.isAtom (PH.partOf a') = false
        · rw [dif_pos h1] at ha; rw [dif_pos h2] at ha'
          simp only [Option.mem_def, Option.some.injEq] at ha ha'
          exact (congrArg Subtype.val ha).trans (congrArg Subtype.val ha').symm
        · rw [dif_neg h2] at ha'; cases ha'
      · rw [dif_neg h1] at ha; cases ha
    have hinj : Function.Injective (fun y : SingState => PH.partOf y.1) := by
      intro y y' h
      exact Subtype.ext (PH.singleton_unique (PH.partOf y.1) y.2 y.1 y'.1 rfl h.symm)
    have hm := scatterArray_member (fun y : SingState => PH.partOf y.1) (fun y => some y.1)
      singListRun.val repInit.val hnd hinj ⟨x, hxs⟩ hmem
    change repRun.val (PH.partOf x) = some x at hm
    rw [← hx, hm]; rfl
  let toS : NewState → Fin N' := eqvS
  let fromS : Fin N' → NewState := eqvS.symm
  let inAtomState : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → Fin (cap p hp).D.N → Fin N' :=
    fun p hp x => toS (Sum.inr ⟨⟨p, hp⟩, x⟩)
  let inSingState : (p : Fin PH.numParts) → (hp : PH.isAtom p = false) → Fin N' :=
    fun p hp => toS (Sum.inl ⟨p, hp⟩)
  let oldState : Fin N' → Fin D.N := fun x' =>
    match fromS x' with
    | Sum.inl sp => (repRun.val sp.1).get (hrep_some sp.1 sp.2)
    | Sum.inr px => ((PH.atomEquiv px.1.1 px.1.2).symm ((cap px.1.1 px.1.2).localProj px.2)).1
  have holdState_inAtom : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (xloc : Fin (cap p hp).D.N),
      oldState (inAtomState p hp xloc) = ((PH.atomEquiv p hp).symm ((cap p hp).localProj xloc)).1 := by
    intro p hp xloc; dsimp only [oldState, inAtomState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have holdState_inSing : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = false),
      PH.partOf (oldState (inSingState p hp)) = p := by
    intro p hp; dsimp only [oldState, inSingState, fromS, toS]; rw [Equiv.symm_apply_apply]
    exact hrep_spec _ _ (Option.some_get _).symm
  let partOfNew : Fin N' → Fin PH.numParts := fun x' =>
    match fromS x' with
    | Sum.inl sp => sp.1
    | Sum.inr px => px.1.1
  have holdState_partOf : ∀ x' : Fin N', PH.partOf (oldState x') = partOfNew x' := by
    intro x'; dsimp only [oldState, partOfNew]
    cases fromS x' with
    | inl sp => exact hrep_spec _ _ (Option.some_get _).symm
    | inr px => exact ((PH.atomEquiv px.1.1 px.1.2).symm _).2
  let nativeCopy : Fin D.N → Fin N' := fun x =>
    if hp : PH.isAtom (PH.partOf x) = true then
      inAtomState (PH.partOf x) hp ((cap (PH.partOf x) hp).nativeEntry (PH.atomEquiv (PH.partOf x) hp ⟨x, rfl⟩))
    else
      inSingState (PH.partOf x) (Bool.eq_false_iff.mpr hp)
  have holdState_nativeCopy : ∀ x : Fin D.N, oldState (nativeCopy x) = x := by
    intro x; dsimp only [nativeCopy]
    split_ifs with hp
    · rw [holdState_inAtom, (cap _ hp).nativeEntry_localProj, Equiv.symm_apply_apply]
    · exact PH.singleton_unique (PH.partOf x) (Bool.eq_false_iff.mpr hp) _ x
        (holdState_inSing _ _) rfl
  -- Size bounds on `N'` and copies per old state:
  have hcopies_le : ∀ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card ≤ 4 := by
    intro x
    set p := PH.partOf x
    by_cases hp : PH.isAtom p = true
    · let f : Fin (cap p hp).D.N → Fin N' := inAtomState p hp
      have hfinj : Function.Injective f := fun a b hab => by
        have h1 := eqvS.injective hab; cases h1; rfl
      have hsub : (Finset.univ.filter fun x' : Fin N' => oldState x' = x) ⊆
          (Finset.univ.filter fun y : Fin (cap p hp).D.N =>
            (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).image f := by
        intro x' hx'
        have hold : oldState x' = x := (Finset.mem_filter.mp hx').2
        have hpn : partOfNew x' = p := by rw [← holdState_partOf x', hold]
        cases hfx : fromS x' with
        | inl sp =>
          have hsp : sp.1 = p := by simpa [partOfNew, hfx] using hpn
          have hsp2 := sp.2; rw [hsp, hp] at hsp2; cases hsp2
        | inr qy =>
          rcases qy with ⟨⟨q, hq⟩, y⟩
          have hqp : q = p := by simpa [partOfNew, hfx] using hpn
          subst q
          have hx'eq : x' = inAtomState p hq y := eqvS.symm.injective (by simp [inAtomState, fromS, toS, hfx])
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx'eq.symm⟩
          rw [hx'eq, holdState_inAtom] at hold
          have hsub' : (PH.atomEquiv p hq).symm ((cap p hq).localProj y) = ⟨x, rfl⟩ := Subtype.ext hold
          have := congrArg (PH.atomEquiv p hq) hsub'
          simpa using this
      calc (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
          ≤ ((Finset.univ.filter fun y : Fin (cap p hp).D.N =>
              (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).image f).card := Finset.card_le_card hsub
        _ = (Finset.univ.filter fun y : Fin (cap p hp).D.N =>
              (cap p hp).localProj y = PH.atomEquiv p hp ⟨x, rfl⟩).card := Finset.card_image_of_injective _ hfinj
        _ ≤ 4 := (cap p hp).copies_per_vertex_le _
    · have hna : PH.isAtom p = false := Bool.eq_false_iff.mpr hp
      have hsub : (Finset.univ.filter fun x' : Fin N' => oldState x' = x) ⊆ {inSingState p hna} := by
        intro x' hx'
        have hold : oldState x' = x := (Finset.mem_filter.mp hx').2
        have hpn : partOfNew x' = p := by rw [← holdState_partOf x', hold]
        rw [Finset.mem_singleton]
        cases hfx : fromS x' with
        | inl sp =>
          have hsp : sp.1 = p := by simpa [partOfNew, hfx] using hpn
          apply eqvS.symm.injective
          simp only [inSingState, fromS, toS, Equiv.symm_apply_apply, hfx]
          congr 1; exact Subtype.ext hsp
        | inr qy =>
          have hqp : qy.1.1 = p := by simpa [partOfNew, hfx] using hpn
          exact absurd (hqp ▸ qy.1.2) hp
      calc (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
          ≤ ({inSingState p hna} : Finset (Fin N')).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ 4 := by norm_num
  have hN'_le : N' ≤ 4 * D.N := by
    have hsum : ∑ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card = N' := by
      rw [← Finset.card_biUnion]
      · have heq : (Finset.univ : Finset (Fin D.N)).biUnion
            (fun x => Finset.univ.filter fun x' : Fin N' => oldState x' = x) = Finset.univ := by
          ext x'; simp
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x' hx' hy'
        exact hxy ((Finset.mem_filter.mp hx').2.symm.trans (Finset.mem_filter.mp hy').2)
    rw [← hsum]
    calc ∑ x : Fin D.N, (Finset.univ.filter fun x' : Fin N' => oldState x' = x).card
        ≤ ∑ _x : Fin D.N, 4 := Finset.sum_le_sum fun x _ => hcopies_le x
      _ = 4 * D.N := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  -- 2. Substituted arcs: internal local arcs + replicated outside arcs!
  let isOutsideArc : Fin D.M → Bool := fun e =>
    !(PH.isAtom (PH.partOf (D.src e)) && decide (PH.partOf (D.src e) = PH.partOf (D.dst e)))
  -- Traced arc lists: internal arcs of every capped atom, and outside arcs replicated at the
  -- stored copies of their tails (copy buckets from one scan of the new states).
  let intArcF : Fin PH.numParts → List (Fin N' × Fin N' × ℝ) := fun p =>
      if hp : PH.isAtom p = true then
        (List.finRange (cap p hp).D.M).map fun e =>
          (inAtomState p hp ((cap p hp).D.src e), inAtomState p hp ((cap p hp).D.dst e), (cap p hp).D.len e)
      else []
  let intRun := flatMapTraced 2 intArcF (List.finRange PH.numParts)
  let intArcList : List (Fin N' × Fin N' × ℝ) := intRun.val
  have hintEq : intArcList = (List.finRange PH.numParts).flatMap intArcF :=
    flatMapTraced_val 2 intArcF _
  let copiesRun := buildBuckets (n := D.N) oldState id (List.finRange N')
  have hcopiesEq : ∀ v, copiesRun.val v = (List.finRange N').filter fun x' => decide (oldState x' = v) :=
    fun v => by
      change (buildBuckets oldState id (List.finRange N')).val v = _
      rw [buildBuckets_val, List.map_id]
  let outArcF : Fin D.M → List (Fin N' × Fin N' × ℝ) := fun e =>
      if isOutsideArc e = true then
        (copiesRun.val (D.src e)).map fun x' => (x', nativeCopy (D.dst e), D.len e)
      else []
  let outRun := flatMapTraced 4 outArcF (List.finRange D.M)
  let outArcList : List (Fin N' × Fin N' × ℝ) := outRun.val
  have houtEq : outArcList = (List.finRange D.M).flatMap fun e =>
      if isOutsideArc e = true then
        ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map fun x' =>
          (x', nativeCopy (D.dst e), D.len e)
      else [] := by
    change (flatMapTraced 4 outArcF (List.finRange D.M)).val = _
    rw [flatMapTraced_val]
    congr 1; funext e
    simp only [outArcF, hcopiesEq]
  let allArcs : List (Fin N' × Fin N' × ℝ) := intArcList ++ outArcList
  have hintArc_len : intArcList.length ≤ 8 * D.M + 2 * D.N := by
    have h1 : intArcList.length =
        ∑ p : Fin PH.numParts, if hp : PH.isAtom p = true then (cap p hp).D.M else 0 := by
      rw [hintEq, List.length_flatMap]
      have hmap : ∀ (l : List (Fin PH.numParts)),
          (l.map fun p => (if hp : PH.isAtom p = true then
            (List.finRange (cap p hp).D.M).map (fun e =>
              (inAtomState p hp ((cap p hp).D.src e), inAtomState p hp ((cap p hp).D.dst e), (cap p hp).D.len e))
            else []).length).sum =
          (l.map fun p => if hp : PH.isAtom p = true then (cap p hp).D.M else 0).sum := by
        intro l; congr 1; congr 1; funext p; split_ifs <;> simp
      rw [hmap, ← Fin.sum_univ_def]
    have hsum_n : (∑ p : AtomPart, (PH.atom p.1 p.2).graph.n) ≤ D.N := by
      have hcard_eq : ∀ p : AtomPart,
          (PH.atom p.1 p.2).graph.n = (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p.1).card := by
        intro p
        rw [← Fintype.card_fin (PH.atom p.1 p.2).graph.n, ← Fintype.card_congr (PH.atomEquiv p.1 p.2), Fintype.card_subtype]
      simp_rw [hcard_eq]
      calc ∑ p : AtomPart, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p.1).card
          = ∑ p ∈ Finset.univ.filter (fun p : Fin PH.numParts => PH.isAtom p = true),
              (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card := by
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
              (fun a _ b _ h => Subtype.ext h)
              (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ p : Fin PH.numParts, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = D.N := by
            rw [← Finset.card_biUnion]
            · have : (Finset.univ : Finset (Fin PH.numParts)).biUnion
                (fun p => Finset.univ.filter fun x : Fin D.N => PH.partOf x = p) = Finset.univ := by
                ext x; simp
              rw [this, Finset.card_univ, Fintype.card_fin]
            · intro p _ q _ hpq; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx hy
              exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    have hsplit : (∑ p : Fin PH.numParts, if hp : PH.isAtom p = true then (cap p hp).D.M else 0) =
        ∑ p : AtomPart, (cap p.1 p.2).D.M := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : Fin PH.numParts => PH.isAtom p = true) Finset.univ)]
      · refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun p hp => by rw [dif_pos (Finset.mem_filter.mp hp).2])
      · intro p _ hp
        rw [Finset.mem_filter] at hp
        have hne : ¬ PH.isAtom p = true := fun h => hp ⟨Finset.mem_univ _, h⟩
        exact dif_neg hne
    rw [h1, hsplit]
    calc ∑ p : AtomPart, (cap p.1 p.2).D.M
        ≤ ∑ p : AtomPart, (8 * (PH.atom p.1 p.2).graph.m + 2 * (PH.atom p.1 p.2).graph.n) :=
          Finset.sum_le_sum fun p _ => (cap p.1 p.2).M_le
      _ = 8 * (∑ p : AtomPart, (PH.atom p.1 p.2).graph.m) +
          2 * (∑ p : AtomPart, (PH.atom p.1 p.2).graph.n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * D.M + 2 * D.N := by
          have hm_le : (∑ p : AtomPart, (PH.atom p.1 p.2).graph.m) ≤ D.M := PH.atom_edges_sum_le
          omega
  have houtArc_len : outArcList.length ≤ 4 * D.M := by
    rw [houtEq, List.length_flatMap]
    have hle_each : ∀ e : Fin D.M,
        (if isOutsideArc e = true then
          ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map (fun x' =>
            (x', nativeCopy (D.dst e), D.len e))
        else []).length ≤ 4 := by
      intro e
      split_ifs
      · rw [List.length_map]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        rw [show ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).toFinset =
          Finset.univ.filter fun x' : Fin N' => oldState x' = D.src e by ext x'; simp]
        exact hcopies_le (D.src e)
      · simp
    calc ((List.finRange D.M).map fun e => (if isOutsideArc e = true then
            ((List.finRange N').filter fun x' => decide (oldState x' = D.src e)).map (fun x' =>
              (x', nativeCopy (D.dst e), D.len e))
          else []).length).sum
        ≤ ((List.finRange D.M).map fun _ => 4).sum := by
          clear hN'_le hintArc_len
          generalize List.finRange D.M = l
          induction l with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hle_each hd) ih
      _ = 4 * D.M := by simp [List.sum_replicate, mul_comm]
  have hallArcs_spec : ∀ a ∈ allArcs,
      0 ≤ a.2.2 ∧
      phys.dist (D.proj (oldState a.1)) (D.proj (oldState a.2.1)) ≤ (a.2.2 : WithTop ℝ) ∧
      ((∃ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (e : Fin (cap p hp).D.M),
          a.1 = inAtomState p hp ((cap p hp).D.src e) ∧
          a.2.1 = inAtomState p hp ((cap p hp).D.dst e) ∧
          a.2.2 = (cap p hp).D.len e) ∨
       (∃ e : Fin D.M, isOutsideArc e = true ∧
          oldState a.1 = D.src e ∧ a.2.1 = nativeCopy (D.dst e) ∧ a.2.2 = D.len e)) := by
    intro a ha
    rcases List.mem_append.mp ha with hi | ho
    · rw [hintEq] at hi
      obtain ⟨p, _, hp_mem⟩ := List.mem_flatMap.mp hi
      dsimp only [intArcF] at hp_mem
      split_ifs at hp_mem with hp
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp_mem
        refine ⟨(cap p hp).D.len_nonneg e, ?_, Or.inl ⟨p, hp, e, rfl, rfl, rfl⟩⟩
        rw [holdState_inAtom, holdState_inAtom]
        have h1 := PH.atom_proj_eq p hp ((PH.atomEquiv p hp).symm ((cap p hp).localProj ((cap p hp).D.src e)))
        have h2 := PH.atom_proj_eq p hp ((PH.atomEquiv p hp).symm ((cap p hp).localProj ((cap p hp).D.dst e)))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [h1, h2, ← (cap p hp).proj_eq, ← (cap p hp).proj_eq]
        exact (cap p hp).D.arc_feasible e
      · cases hp_mem
    · rw [houtEq] at ho
      obtain ⟨e, _, he_mem⟩ := List.mem_flatMap.mp ho
      split_ifs at he_mem with hout
      · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp he_mem
        have hold : oldState x' = D.src e := of_decide_eq_true (List.mem_filter.mp hx').2
        refine ⟨D.len_nonneg e, ?_, Or.inr ⟨e, hout, hold, rfl, rfl⟩⟩
        rw [hold, holdState_nativeCopy]; exact D.arc_feasible e
      · cases he_mem
  let adjRun := buildBuckets (n := N') (fun i : Fin allArcs.length => (allArcs[i.1]'i.isLt).1)
    id (List.finRange allArcs.length)
  have hadjEq : ∀ u, adjRun.val u =
      (List.finRange allArcs.length).filter fun i => decide ((allArcs[i.1]'i.isLt).1 = u) := fun u => by
    change (buildBuckets _ id (List.finRange allArcs.length)).val u = _
    rw [buildBuckets_val, List.map_id]
  let D' : StateGraph phys :=
    { N := N'
      M := allArcs.length
      src := fun i => (allArcs[i.1]'i.isLt).1
      dst := fun i => (allArcs[i.1]'i.isLt).2.1
      len := fun i => (allArcs[i.1]'i.isLt).2.2
      len_nonneg := fun i => (hallArcs_spec _ (List.getElem_mem i.isLt)).1
      proj := fun x' => D.proj (oldState x')
      arc_feasible := fun i => (hallArcs_spec _ (List.getElem_mem i.isLt)).2.1
      outAdj := fun u => adjRun.val u
      outAdj_mem := fun _ _ => by rw [hadjEq]; simp
      outAdj_nodup := fun u => by rw [hadjEq]; exact (List.nodup_finRange _).filter _
      outAdj_sum_len := by
        simp_rw [hadjEq]
        have hcount : ∀ u : Fin N',
            ((List.finRange allArcs.length).filter fun i => decide ((allArcs[i.1]'i.isLt).1 = u)).length =
            ∑ i : Fin allArcs.length, if (allArcs[i.1]'i.isLt).1 = u then 1 else 0 := by
          intro u
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun i : Fin allArcs.length => (allArcs[i.1]'i.isLt).1 = u) by ext i; simp]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_fin allArcs.length }
  -- 3. Substituted ordered hierarchy `H' : OrderedHierarchy D'`:
  let NewNode := IntPH ⊕ (SingPart ⊕ (Σ p : AtomPart, Fin (cap p.1 p.2).H.K))
  -- Dense numbering of the new nodes: packed internal nodes of `PH`, then block offsets over parts.
  let intListRun := filterTraced PH.isInternal (List.finRange PH.K)
  have hintNodup : intListRun.val.Nodup := by
    change (filterTraced PH.isInternal (List.finRange PH.K)).val.Nodup
    rw [filterTraced_val]; exact (List.nodup_finRange _).filter _
  have hintMem : ∀ u, u ∈ intListRun.val ↔ PH.isInternal u = true := fun u => by
    change u ∈ (filterTraced PH.isInternal (List.finRange PH.K)).val ↔ _
    rw [filterTraced_val]; simp
  let intPackRun := packVertices intListRun.val hintNodup
  let szH : Fin PH.numParts → ℕ := partBlockSize PH.isAtom (fun p hp => (cap p hp).H.K)
  let packHRun := buildSigmaPacking szH
  let K' : ℕ := intPackRun.val.inverse.size + packHRun.val.total
  let eqvK : NewNode ≃ Fin K' :=
    (Equiv.sumCongr
      ((Equiv.subtypeEquivRight (fun u => (hintMem u).symm)).trans
        (intPackRun.val.equivSubtype hintNodup))
      ((partSigmaEquiv PH.isAtom (fun p hp => (cap p hp).H.K)).trans packHRun.val.equiv)).trans
      finSumFinEquiv
  -- Stored part of every leaf of `PH`.
  let leafInit := initTableTraced PH.K (none : Option (Fin PH.numParts))
  let leafPartRun := scatterArray PH.partLeaf (fun p => some p) (List.finRange PH.numParts) leafInit.val
  have hleafPart : ∀ p, leafPartRun.val (PH.partLeaf p) = some p := fun p =>
    scatterArray_member PH.partLeaf (fun p => some p) _ _ (List.nodup_finRange _) PH.partLeaf_inj p
      (List.mem_finRange p)
  let toK : NewNode → Fin K' := eqvK
  let fromK : Fin K' → NewNode := eqvK.symm
  let liftPHNode : Fin PH.K → Fin K' := fun u =>
    if hu : PH.isInternal u = true then
      toK (Sum.inl ⟨u, hu⟩)
    else
      have hmem : (leafPartRun.val u).isSome := by
        have hr : u ∈ Set.range PH.partLeaf := by
          by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
        obtain ⟨p, rfl⟩ := hr
        rw [hleafPart]; rfl
      let p := (leafPartRun.val u).get hmem
      if hp : PH.isAtom p = true then
        toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
      else
        toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩))
  let toPHNode : Fin K' → Fin PH.K := fun w =>
    match fromK w with
    | Sum.inl u => u.1
    | Sum.inr (Sum.inl sp) => PH.partLeaf sp.1
    | Sum.inr (Sum.inr pv) => PH.partLeaf pv.1.1
  have hliff_int : ∀ (u : Fin PH.K) (hu : PH.isInternal u = true),
      liftPHNode u = toK (Sum.inl ⟨u, hu⟩) := fun u hu => dif_pos hu
  have hliff_part : ∀ (p : Fin PH.numParts),
      liftPHNode (PH.partLeaf p) =
        if hp : PH.isAtom p = true then toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
        else toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩)) := by
    intro p
    have hnot : PH.isInternal (PH.partLeaf p) ≠ true := fun h => ((PH.isInternal_iff _).mp h) ⟨p, rfl⟩
    dsimp only [liftPHNode]; rw [dif_neg hnot]
    have hchoose : ∀ h, (leafPartRun.val (PH.partLeaf p)).get h = p := fun h => by
      simp only [hleafPart, Option.get_some]
    have hfn : ∀ q : Fin PH.numParts, q = p →
        (if hp : PH.isAtom q = true then toK (Sum.inr (Sum.inr ⟨⟨q, hp⟩, (cap q hp).singleRoot⟩))
         else toK (Sum.inr (Sum.inl ⟨q, Bool.eq_false_iff.mpr hp⟩))) =
        (if hp : PH.isAtom p = true then toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).singleRoot⟩))
         else toK (Sum.inr (Sum.inl ⟨p, Bool.eq_false_iff.mpr hp⟩))) := by
      rintro q rfl; rfl
    exact hfn _ (hchoose _)
  have htoPH_lift : ∀ u : Fin PH.K, toPHNode (liftPHNode u) = u := by
    intro u
    by_cases hu : PH.isInternal u = true
    · rw [hliff_int u hu]; simp [toPHNode, fromK, toK]
    · obtain ⟨p, rfl⟩ : u ∈ Set.range PH.partLeaf := by
        by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
      rw [hliff_part p]; split_ifs <;> simp [toPHNode, fromK, toK]
  have hlift_inj : Function.Injective liftPHNode := fun a b hab => by
    have := congrArg toPHNode hab; rwa [htoPH_lift, htoPH_lift] at this
  have hparent_isInt : ∀ u par : Fin PH.K, PH.parent u = some par → PH.isInternal par = true := by
    intro u par hpar; rw [PH.isInternal_iff]; rintro ⟨p, rfl⟩; exact PH.partLeaf_is_leaf p u hpar
  let parentK : Fin K' → Option (Fin K') := fun w =>
    match fromK w with
    | Sum.inl u => (PH.parent u.1).map liftPHNode
    | Sum.inr (Sum.inl sp) => (PH.parent (PH.partLeaf sp.1)).map liftPHNode
    | Sum.inr (Sum.inr pv) =>
      match (cap pv.1.1 pv.1.2).H.parent pv.2 with
      | none => (PH.parent (PH.partLeaf pv.1.1)).map liftPHNode
      | some q => some (toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)))
  have hparent_lift : ∀ u : Fin PH.K, parentK (liftPHNode u) = (PH.parent u).map liftPHNode := by
    intro u
    by_cases hu : PH.isInternal u = true
    · rw [hliff_int u hu]; simp [parentK, fromK, toK]
    · obtain ⟨p, rfl⟩ : u ∈ Set.range PH.partLeaf := by
        by_contra hnot; exact hu ((PH.isInternal_iff u).mpr hnot)
      rw [hliff_part p]; split_ifs with hp
      · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only
        rw [(cap p hp).singleRoot_isRoot]
      · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]
  have hcap_root_eq : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (v : Fin (cap p hp).H.K),
      (cap p hp).H.parent v = none → v = (cap p hp).singleRoot := by
    intro p hp v hv
    have h1 := (cap p hp).all_rootOf_eq v
    have h2 := rootOf_eq_parentRoot (cap p hp).H (cap p hp).isAnc_root v
    rw [parentRoot] at h2
    split at h2
    · exact h2.symm.trans h1
    · next q hq => rw [hv] at hq; cases hq
  let depthK : Fin K' → ℕ := fun w =>
    match fromK w with
    | Sum.inl u => PH.depth u.1
    | Sum.inr (Sum.inl sp) => PH.depth (PH.partLeaf sp.1)
    | Sum.inr (Sum.inr pv) => PH.depth (PH.partLeaf pv.1.1) + (cap pv.1.1 pv.1.2).H.depth pv.2
  have hdepth_rootK : ∀ w, parentK w = none → depthK w = 0 := by
    intro w hw; dsimp only [parentK, depthK] at hw ⊢
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; cases hp : PH.parent u.1 with
      | none => exact PH.depth_root u.1 hp
      | some _ => simp [hp] at hw
    | inr r =>
      cases r with
      | inl p =>
        rw [hf] at hw; cases hp : PH.parent (PH.partLeaf p.1) with
        | none => exact PH.depth_root _ hp
        | some _ => simp [hp] at hw
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw; dsimp only at hw
          have hd0 := (cap pv.1.1 pv.1.2).H.depth_root pv.2 hv
          cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => dsimp only; rw [PH.depth_root _ hp, hd0]
          | some _ => simp [hp] at hw
        | some _ => rw [hv] at hw; cases hw
  have hdepth_childK : ∀ w par, parentK w = some par → depthK w = depthK par + 1 := by
    intro w par hw; dsimp only [parentK, depthK] at hw ⊢
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; cases hp : PH.parent u.1 with
      | none => simp [hp] at hw
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hw
        subst hw
        rw [hliff_int p (hparent_isInt u.1 p hp)]
        simp only [fromK, toK, Equiv.symm_apply_apply]
        exact PH.depth_child u.1 p hp
    | inr r =>
      cases r with
      | inl p =>
        rw [hf] at hw; cases hp : PH.parent (PH.partLeaf p.1) with
        | none => simp [hp] at hw
        | some par0 =>
          simp only [hp, Option.map_some, Option.some.injEq] at hw
          subst hw
          rw [hliff_int par0 (hparent_isInt _ par0 hp)]
          simp only [fromK, toK, Equiv.symm_apply_apply]
          exact PH.depth_child _ par0 hp
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw
          have hd0 := (cap pv.1.1 pv.1.2).H.depth_root pv.2 hv
          cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hw
          | some par0 =>
            simp only [hp, Option.map_some, Option.some.injEq] at hw
            subst hw
            rw [hliff_int par0 (hparent_isInt _ par0 hp)]
            simp only [fromK, toK, Equiv.symm_apply_apply, hd0, add_zero]
            exact PH.depth_child _ par0 hp
        | some q =>
          rw [hv] at hw
          have hpar : par = toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)) := (Option.some.inj hw).symm
          subst hpar
          simp only [fromK, toK, Equiv.symm_apply_apply]
          have hdq := (cap pv.1.1 pv.1.2).H.depth_child pv.2 q hv
          omega
  let leafK : Fin D'.N → Fin K' := fun x' =>
    match fromS x' with
    | Sum.inl sp => toK (Sum.inr (Sum.inl sp))
    | Sum.inr ax => toK (Sum.inr (Sum.inr ⟨ax.1, (cap ax.1.1 ax.1.2).H.leaf ax.2⟩))
  have hleaf_inAtom : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true) (xloc : Fin (cap p hp).D.N),
      leafK (inAtomState p hp xloc) = toK (Sum.inr (Sum.inr ⟨⟨p, hp⟩, (cap p hp).H.leaf xloc⟩)) := by
    intro p hp xloc; dsimp only [leafK, inAtomState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have hleaf_inSing : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = false),
      leafK (inSingState p hp) = toK (Sum.inr (Sum.inl ⟨p, hp⟩)) := by
    intro p hp; dsimp only [leafK, inSingState, fromS, toS]; rw [Equiv.symm_apply_apply]
  have hleaf_injK : Function.Injective leafK := by
    intro a b hab
    dsimp only [leafK] at hab
    apply eqvS.symm.injective
    change fromS a = fromS b
    cases hfa : fromS a with
    | inl sa =>
      cases hfb : fromS b with
      | inl sb =>
        rw [hfa, hfb] at hab
        have h1 := eqvK.injective hab; cases h1; rfl
      | inr pb => rw [hfa, hfb] at hab; cases eqvK.injective hab
    | inr pa =>
      cases hfb : fromS b with
      | inl sb => rw [hfa, hfb] at hab; cases eqvK.injective hab
      | inr pb =>
        rw [hfa, hfb] at hab
        rcases pa with ⟨ap1, x1⟩; rcases pb with ⟨ap2, x2⟩
        have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hab))
        have hap : ap1 = ap2 := congrArg Sigma.fst h2
        subst hap
        have hl : (cap ap1.1 ap1.2).H.leaf x1 = (cap ap1.1 ap1.2).H.leaf x2 :=
          eq_of_heq (Sigma.mk.inj h2).2
        rw [(cap ap1.1 ap1.2).H.leaf_inj hl]
  have hleaf_is_leafK : ∀ x' w, parentK w ≠ some (leafK x') := by
    intro x' w hw
    have hnot_int : ∀ (u : Fin PH.K) (hu : PH.isInternal u = true), toK (Sum.inl ⟨u, hu⟩) ≠ leafK x' := by
      intro u hu h; dsimp only [leafK] at h
      cases hfx : fromS x' <;> (rw [hfx] at h; dsimp only at h; cases eqvK.injective h)
    dsimp only [parentK] at hw
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hw; dsimp only at hw; cases hp : PH.parent u.1 with
      | none => simp [hp] at hw
      | some par =>
        simp only [hp, Option.map_some, Option.some.injEq] at hw
        rw [hliff_int par (hparent_isInt u.1 par hp)] at hw
        exact hnot_int par _ hw
    | inr r =>
      cases r with
      | inl sp =>
        rw [hf] at hw; dsimp only at hw; cases hp : PH.parent (PH.partLeaf sp.1) with
        | none => simp [hp] at hw
        | some par =>
          simp only [hp, Option.map_some, Option.some.injEq] at hw
          rw [hliff_int par (hparent_isInt _ par hp)] at hw
          exact hnot_int par _ hw
      | inr pv =>
        rw [hf] at hw; dsimp only at hw
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hw; cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hw
          | some par =>
            simp only [hp, Option.map_some, Option.some.injEq] at hw
            rw [hliff_int par (hparent_isInt _ par hp)] at hw
            exact hnot_int par _ hw
        | some q =>
          rw [hv] at hw; have h1 := Option.some.inj hw
          dsimp only [leafK] at h1
          cases hfx : fromS x' with
          | inl sp => rw [hfx] at h1; cases eqvK.injective h1
          | inr ax =>
            rw [hfx] at h1
            rcases pv with ⟨ap1, v1⟩; rcases ax with ⟨ap2, x2⟩
            have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective h1))
            have hap : ap1 = ap2 := congrArg Sigma.fst h2
            subst hap
            have hql : q = (cap ap1.1 ap1.2).H.leaf x2 := eq_of_heq (Sigma.mk.inj h2).2
            rw [hql] at hv
            exact (cap ap1.1 ap1.2).H.leaf_is_leaf x2 v1 hv
  let isIntK : Fin K' → Bool := fun w =>
    match fromK w with
    | Sum.inl _ => true
    | Sum.inr (Sum.inl _) => false
    | Sum.inr (Sum.inr pv) => (cap pv.1.1 pv.1.2).H.isInternal pv.2
  have hisInt_iffK : ∀ w, isIntK w = true ↔ w ∉ Set.range leafK := by
    intro w; dsimp only [isIntK]
    cases hf : fromK w with
    | inl u =>
      simp only [true_iff, Set.mem_range, not_exists]
      intro x' hx'; have h1 := congrArg fromK hx'; rw [hf] at h1
      dsimp only [leafK, fromK, toK] at h1
      cases hfx : fromS x' <;> (rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1; cases h1)
    | inr r =>
      cases r with
      | inl sp =>
        simp only [Bool.false_eq_true, false_iff, not_not, Set.mem_range]
        refine ⟨inSingState sp.1 sp.2, ?_⟩
        rw [hleaf_inSing]; exact eqvK.symm.injective (by simp [fromK, toK, hf])
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        rw [(cap ap.1 ap.2).H.isInternal_iff]
        simp only [Set.mem_range, not_exists]
        constructor
        · intro hnot x' hx'
          have h1 := congrArg fromK hx'; rw [hf] at h1
          dsimp only [leafK, fromK, toK] at h1
          cases hfx : fromS x' with
          | inl _ => rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1; cases h1
          | inr ax =>
            rw [hfx] at h1; dsimp only at h1; rw [Equiv.symm_apply_apply] at h1
            rcases ax with ⟨ap2, xloc⟩
            have h2 := Sum.inr.inj (Sum.inr.inj h1)
            have hap : ap2 = ap := congrArg Sigma.fst h2
            subst hap
            have hlv : (cap ap2.1 ap2.2).H.leaf xloc = v := eq_of_heq (Sigma.mk.inj h2).2
            exact hnot xloc hlv
        · intro hnot xloc hxloc
          apply hnot (inAtomState ap.1 ap.2 xloc)
          rw [hleaf_inAtom, hxloc]
          exact eqvK.symm.injective (by dsimp only [fromK, toK] at hf ⊢; rw [Equiv.symm_apply_apply, hf])
  have hdeg2K : ∀ w, isIntK w = true →
      2 ≤ (Finset.univ.filter fun ch : Fin K' => parentK ch = some w).card := by
    intro w hw
    cases hf : fromK w with
    | inl u =>
      have hw_eq : w = liftPHNode u.1 := by
        rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hf])
      subst hw_eq
      have hsub : (Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).image liftPHNode ⊆
          Finset.univ.filter fun ch : Fin K' => parentK ch = some (liftPHNode u.1) := by
        intro ch hch
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hch
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hparent_lift c, (Finset.mem_filter.mp hc).2]; rfl
      calc 2 ≤ (Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).card :=
            PH.internal_deg_ge_two u.1 u.2
        _ = ((Finset.univ.filter fun c : Fin PH.K => PH.parent c = some u.1).image liftPHNode).card :=
            (Finset.card_image_of_injective _ hlift_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
    | inr r =>
      cases r with
      | inl sp => simp [isIntK, hf] at hw
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hf] using hw
        have hw_eq : w = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
          eqvK.symm.injective (by simp [fromK, toK, hf])
        subst hw_eq
        let f : Fin (cap ap.1 ap.2).H.K → Fin K' := fun q => toK (Sum.inr (Sum.inr ⟨ap, q⟩))
        have hfinj : Function.Injective f := fun a b hab => by
          have := eqvK.injective hab; cases this; rfl
        have hsub : (Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
            (cap ap.1 ap.2).H.parent q = some v).image f ⊆
            Finset.univ.filter fun ch : Fin K' => parentK ch = some (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) := by
          intro ch hch
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hch
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [parentK, f, fromK, toK]
          rw [Equiv.symm_apply_apply]; dsimp only
          rw [(Finset.mem_filter.mp hq).2]
        calc 2 ≤ (Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
              (cap ap.1 ap.2).H.parent q = some v).card :=
            (cap ap.1 ap.2).H.internal_deg_ge_two v hv_int
          _ = ((Finset.univ.filter fun q : Fin (cap ap.1 ap.2).H.K =>
              (cap ap.1 ap.2).H.parent q = some v).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ _ := Finset.card_le_card hsub
  let heightK : Fin K' → ℝ := fun w =>
    match fromK w with
    | Sum.inl u => PH.height u.1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr pv) => (cap pv.1.1 pv.1.2).H.height pv.2
  have hheight_posK : ∀ w, isIntK w = true → 0 < heightK w := by
    intro w hw; dsimp only [isIntK, heightK] at hw ⊢
    cases hf : fromK w with
    | inl u => exact PH.height_pos u.1 u.2
    | inr r =>
      cases r with
      | inl _ => rw [hf] at hw; cases hw
      | inr pv => rw [hf] at hw; dsimp only at hw; exact (cap pv.1.1 pv.1.2).H.height_pos pv.2 hw
  have hheight_monoK : ∀ w par, isIntK w = true → parentK w = some par → heightK w ≤ heightK par := by
    intro w par hw hpar; dsimp only [parentK] at hpar
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hpar; cases hp : PH.parent u.1 with
      | none => simp [hp] at hpar
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpar
        subst hpar
        rw [hliff_int p (hparent_isInt u.1 p hp)]
        dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
        exact PH.height_mono u.1 p u.2 hp
    | inr r =>
      cases r with
      | inl _ => simp [isIntK, hf] at hw
      | inr pv =>
        rcases pv with ⟨ap, v⟩
        have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hf] using hw
        rw [hf] at hpar; dsimp only at hpar
        cases hv : (cap ap.1 ap.2).H.parent v with
        | none =>
          rw [hv] at hpar
          cases hp : PH.parent (PH.partLeaf ap.1) with
          | none => simp [hp] at hpar
          | some p =>
            simp only [hp, Option.map_some, Option.some.injEq] at hpar
            subst hpar
            rw [hliff_int p (hparent_isInt _ p hp)]
            dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
            exact ((cap ap.1 ap.2).height_le_c v hv_int).trans (PH.atom_cutoff_le_parent ap.1 ap.2 p hp)
        | some q =>
          rw [hv] at hpar
          have hpeq : par = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) := (Option.some.inj hpar).symm
          subst hpeq
          dsimp only [heightK]; rw [hf]; simp only [fromK, toK, Equiv.symm_apply_apply]
          exact (cap ap.1 ap.2).H.height_mono v q hv_int hv
  -- Ancestor & root helpers for `parentK`:
  let isAncK : Fin K' → Fin K' → Prop := ParentAnc parentK
  have hisAnc_reflK : ∀ w, isAncK w w := fun _ => Relation.ReflTransGen.refl
  have hisAnc_parentK : ∀ w par, parentK w = some par → ∀ a, isAncK a w ↔ a = w ∨ isAncK a par := by
    intro w par hpar a
    constructor
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | @tail b _ hab hbw => rw [hpar] at hbw; exact Or.inr ((Option.some.inj hbw.symm) ▸ hab)
    · rintro (rfl | hap)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail hap hpar
  have hisAnc_rootK : ∀ r a : Fin K', parentK r = none → isAncK a r → a = r := by
    intro r a hr h; cases h with | refl => rfl | @tail _ _ _ h' => rw [hr] at h'; cases h'
  -- Key structural transport lemmas between `PH`, `(cap p hp).H`, and `parentK`!
  have htoPH_leaf : ∀ x' : Fin D'.N, toPHNode (leafK x') = PH.partLeaf (PH.partOf (oldState x')) := by
    intro x'; rw [holdState_partOf x']; dsimp only [leafK, toPHNode, partOfNew, fromK, toK]
    cases fromS x' <;> simp
  have htoPH_step : ∀ w par : Fin K', parentK w = some par →
      toPHNode w = toPHNode par ∨ PH.parent (toPHNode w) = some (toPHNode par) := by
    intro w par hpar; dsimp only [parentK] at hpar
    cases hf : fromK w with
    | inl u =>
      rw [hf] at hpar; dsimp only at hpar; cases hp : PH.parent u.1 with
      | none => simp [hp] at hpar
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hpar
        subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
    | inr r =>
      cases r with
      | inl sp =>
        rw [hf] at hpar; dsimp only at hpar; cases hp : PH.parent (PH.partLeaf sp.1) with
        | none => simp [hp] at hpar
        | some p =>
          simp only [hp, Option.map_some, Option.some.injEq] at hpar
          subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
      | inr pv =>
        rw [hf] at hpar; dsimp only at hpar
        cases hv : (cap pv.1.1 pv.1.2).H.parent pv.2 with
        | none =>
          rw [hv] at hpar; dsimp only at hpar; cases hp : PH.parent (PH.partLeaf pv.1.1) with
          | none => simp [hp] at hpar
          | some p =>
            simp only [hp, Option.map_some, Option.some.injEq] at hpar
            subst hpar; right; rw [htoPH_lift]; dsimp only [toPHNode]; rw [hf]; exact hp
        | some q =>
          rw [hv] at hpar; dsimp only at hpar
          have hpeq : par = toK (Sum.inr (Sum.inr ⟨pv.1, q⟩)) := (Option.some.inj hpar).symm
          subst hpeq; left; dsimp only [toPHNode, fromK, toK] at hf ⊢; rw [hf, Equiv.symm_apply_apply]
  have htoPH_anc : ∀ a w : Fin K', isAncK a w → PH.isAnc (toPHNode a) (toPHNode w) := by
    intro a w h
    induction h with
    | refl => exact PH.isAnc_refl _
    | @tail b c _ hbc ih =>
      rcases htoPH_step c b hbc with heq | hpar
      · rwa [heq]
      · exact (PH.isAnc_parent _ _ hpar _).mpr (Or.inr ih)
  have hPH_anc_to_K : ∀ a u : Fin PH.K, PH.isAnc a u → isAncK (liftPHNode a) (liftPHNode u) := by
    intro a u h
    have hgen : ∀ d (v : Fin PH.K), PH.depth v = d → PH.isAnc a v → isAncK (liftPHNode a) (liftPHNode v) := by
      intro d
      induction d with
      | zero =>
        intro v hd hav
        cases hp : PH.parent v with
        | none => rw [PH.isAnc_root v a hp hav]; exact Relation.ReflTransGen.refl
        | some p => have := PH.depth_child v p hp; omega
      | succ d ih =>
        intro v hd hav
        cases hp : PH.parent v with
        | none => have := PH.depth_root v hp; omega
        | some p =>
          rcases (PH.isAnc_parent v p hp a).mp hav with rfl | hap
          · exact Relation.ReflTransGen.refl
          · have hpar : parentK (liftPHNode v) = some (liftPHNode p) := by rw [hparent_lift v, hp]; rfl
            exact Relation.ReflTransGen.tail (ih p (by have := PH.depth_child v p hp; omega) hap) hpar
    exact hgen _ u rfl h
  have hcap_anc_to_K : ∀ (ap : AtomPart) (a v : Fin (cap ap.1 ap.2).H.K),
      (cap ap.1 ap.2).H.isAnc a v →
      isAncK (toK (Sum.inr (Sum.inr ⟨ap, a⟩))) (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) := by
    intro ap a v h
    have hpa := (isAnc_iff_parentAnc (cap ap.1 ap.2).H (cap ap.1 ap.2).isAnc_root a v).mp h
    clear h
    induction hpa with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      have hpar : parentK (toK (Sum.inr (Sum.inr ⟨ap, c⟩))) = some (toK (Sum.inr (Sum.inr ⟨ap, b⟩))) := by
        dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hbc]
      exact Relation.ReflTransGen.tail ih hpar
  have hlift_part_anc_leaf : ∀ x' : Fin D'.N, isAncK (liftPHNode (PH.partLeaf (PH.partOf (oldState x')))) (leafK x') := by
    intro x'
    rw [holdState_partOf x']
    cases hfx : fromS x' with
    | inl sp =>
      have hpn : partOfNew x' = sp.1 := by simp [partOfNew, hfx]
      rw [hpn, hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
      have hlf : leafK x' = toK (Sum.inr (Sum.inl sp)) := by simp [leafK, hfx]
      rw [hlf]; exact Relation.ReflTransGen.refl
    | inr ax =>
      rcases ax with ⟨ap, xloc⟩
      have hpn : partOfNew x' = ap.1 := by simp [partOfNew, hfx]
      rw [hpn, hliff_part ap.1, dif_pos ap.2]
      have hlf : leafK x' = toK (Sum.inr (Sum.inr ⟨ap, (cap ap.1 ap.2).H.leaf xloc⟩)) := by simp [leafK, hfx]
      rw [hlf]
      have hroot_anc : (cap ap.1 ap.2).H.isAnc (cap ap.1 ap.2).singleRoot ((cap ap.1 ap.2).H.leaf xloc) := by
        rw [← (cap ap.1 ap.2).all_rootOf_eq ((cap ap.1 ap.2).H.leaf xloc)]
        exact (cap ap.1 ap.2).H.rootOf_anc _
      exact hcap_anc_to_K ap _ _ hroot_anc
  have hatom_anc_implies : ∀ (ap : AtomPart) (v : Fin (cap ap.1 ap.2).H.K) (w : Fin K'),
      isAncK (toK (Sum.inr (Sum.inr ⟨ap, v⟩))) w →
      ∃ q : Fin (cap ap.1 ap.2).H.K, w = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧ (cap ap.1 ap.2).H.isAnc v q := by
    intro ap v w h
    have hgen : ∀ a b : Fin K', ParentAnc parentK a b →
        a = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) →
        ∃ q : Fin (cap ap.1 ap.2).H.K, b = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧ (cap ap.1 ap.2).H.isAnc v q := by
      intro a b hab
      induction hab with
      | refl => intro ha; exact ⟨v, ha, (cap ap.1 ap.2).H.isAnc_refl v⟩
      | @tail c d _ hcd ih =>
        intro ha
        obtain ⟨qc, hceq, hvc⟩ := ih ha
        subst hceq
        dsimp only [parentK] at hcd
        cases hf : fromK d with
        | inl u =>
          rw [hf] at hcd; cases hp : PH.parent u.1 with
          | none => simp [hp] at hcd
          | some par =>
            simp only [hp, Option.map_some, Option.some.injEq] at hcd
            rw [hliff_int par (hparent_isInt u.1 par hp)] at hcd; cases eqvK.injective hcd
        | inr r =>
          cases r with
          | inl sp =>
            rw [hf] at hcd; cases hp : PH.parent (PH.partLeaf sp.1) with
            | none => simp [hp] at hcd
            | some par =>
              simp only [hp, Option.map_some, Option.some.injEq] at hcd
              rw [hliff_int par (hparent_isInt _ par hp)] at hcd; cases eqvK.injective hcd
          | inr pq =>
            rcases pq with ⟨ap2, qd⟩
            rw [hf] at hcd; dsimp only at hcd
            cases hv : (cap ap2.1 ap2.2).H.parent qd with
            | none =>
              rw [hv] at hcd; cases hp : PH.parent (PH.partLeaf ap2.1) with
              | none => simp [hp] at hcd
              | some par =>
                simp only [hp, Option.map_some, Option.some.injEq] at hcd
                rw [hliff_int par (hparent_isInt _ par hp)] at hcd; cases eqvK.injective hcd
            | some qpar =>
              rw [hv] at hcd
              have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective (Option.some.inj hcd)))
              have hap : ap2 = ap := congrArg Sigma.fst h2
              subst hap
              have hqq : qpar = qc := eq_of_heq (Sigma.mk.inj h2).2
              subst hqq
              refine ⟨qd, eqvK.symm.injective (by simp [fromK, toK, hf]), ?_⟩
              exact ((cap ap2.1 ap2.2).H.isAnc_parent qd qpar hv v).mpr (Or.inr hvc)
    exact hgen _ w h rfl
  let rootOfK : Fin K' → Fin K' := fun w => liftPHNode (PH.rootOf (toPHNode w))
  have hrootOf_isRootK : ∀ w, parentK (rootOfK w) = none := fun w => by
    dsimp only [rootOfK]; rw [hparent_lift, PH.rootOf_isRoot]; rfl
  have hrootOf_ancK : ∀ w, isAncK (rootOfK w) w := by
    intro w
    have h1 : isAncK (liftPHNode (PH.rootOf (toPHNode w))) (liftPHNode (toPHNode w)) :=
      hPH_anc_to_K _ _ (PH.rootOf_anc _)
    have h2 : isAncK (liftPHNode (toPHNode w)) w := by
      cases hf : fromK w with
      | inl u =>
        have hw : w = toK (Sum.inl u) := eqvK.symm.injective (by simp [fromK, toK, hf])
        have hto : toPHNode w = u.1 := by simp [toPHNode, hf]
        rw [hto, hliff_int u.1 u.2, ← hw]; exact Relation.ReflTransGen.refl
      | inr r =>
        cases r with
        | inl sp =>
          have hw : w = toK (Sum.inr (Sum.inl sp)) := eqvK.symm.injective (by simp [fromK, toK, hf])
          have hto : toPHNode w = PH.partLeaf sp.1 := by simp [toPHNode, hf]
          rw [hto, hliff_part sp.1, dif_neg (by rw [sp.2]; decide), ← hw]; exact Relation.ReflTransGen.refl
        | inr pv =>
          rcases pv with ⟨ap, v⟩
          have hw : w = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) := eqvK.symm.injective (by simp [fromK, toK, hf])
          have hto : toPHNode w = PH.partLeaf ap.1 := by simp [toPHNode, hf]
          rw [hto, hliff_part ap.1, dif_pos ap.2, hw]
          have hanc : (cap ap.1 ap.2).H.isAnc (cap ap.1 ap.2).singleRoot v := by
            rw [← (cap ap.1 ap.2).all_rootOf_eq v]; exact (cap ap.1 ap.2).H.rootOf_anc v
          exact hcap_anc_to_K ap _ v hanc
    exact Relation.ReflTransGen.trans h1 h2
  -- Links of `H'`: redirected `PH.links` ++ embedded local links of all capped atoms!
  let liftPHLink : PhysLink D → PhysLink D' := fun lk =>
    { x := nativeCopy lk.x
      y := nativeCopy lk.y
      weight := lk.weight
      weight_nonneg := lk.weight_nonneg
      certified := by
        change phys.dist (D.proj (oldState (nativeCopy lk.x))) (D.proj (oldState (nativeCopy lk.y))) ≤ _
        rw [holdState_nativeCopy, holdState_nativeCopy]; exact lk.certified }
  let liftAtomLink : (ap : AtomPart) → PhysLink (cap ap.1 ap.2).D → PhysLink D' := fun ap lk =>
    { x := inAtomState ap.1 ap.2 lk.x
      y := inAtomState ap.1 ap.2 lk.y
      weight := lk.weight
      weight_nonneg := lk.weight_nonneg
      certified := by
        change phys.dist (D.proj (oldState (inAtomState ap.1 ap.2 lk.x)))
          (D.proj (oldState (inAtomState ap.1 ap.2 lk.y))) ≤ _
        rw [holdState_inAtom, holdState_inAtom]
        have h1 := PH.atom_proj_eq ap.1 ap.2 ((PH.atomEquiv ap.1 ap.2).symm ((cap ap.1 ap.2).localProj lk.x))
        have h2 := PH.atom_proj_eq ap.1 ap.2 ((PH.atomEquiv ap.1 ap.2).symm ((cap ap.1 ap.2).localProj lk.y))
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [h1, h2, ← (cap ap.1 ap.2).proj_eq, ← (cap ap.1 ap.2).proj_eq]
        exact lk.certified }
  let oldLinksLifted : List (PhysLink D') := PH.links.map liftPHLink
  let atomLinksLifted : List (PhysLink D') :=
    (List.finRange PH.numParts).flatMap fun p =>
      if hp : PH.isAtom p = true then
        (cap p hp).H.links.map (liftAtomLink ⟨p, hp⟩)
      else []
  let allLinksK : List (PhysLink D') := oldLinksLifted ++ atomLinksLifted
  let childRankK : Fin K' → Fin K' → ℕ := fun C ch =>
    match fromK C with
    | Sum.inl u => PH.childRank u.1 (toPHNode ch)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr pv) =>
      match fromK ch with
      | Sum.inr (Sum.inr pq) =>
        if h : pq.1 = pv.1 then (cap pv.1.1 pv.1.2).H.childRank pv.2 (h ▸ pq.2) else 0
      | _ => 0
  let H' : OrderedHierarchy D' :=
    { K := K'
      parent := parentK
      depth := depthK
      depth_root := hdepth_rootK
      depth_child := hdepth_childK
      leaf := leafK
      leaf_inj := hleaf_injK
      leaf_is_leaf := hleaf_is_leafK
      isInternal := isIntK
      isInternal_iff := hisInt_iffK
      internal_deg_ge_two := hdeg2K
      height := heightK
      height_pos := hheight_posK
      height_mono := hheight_monoK
      c0 := PH.c0
      c0_ge_one := by linarith [PH.c0_ge_two]
      links := allLinksK
      rootRank := fun w => PH.rootRank (toPHNode w)
      childRank := childRankK
      isAnc := isAncK
      isAnc_refl := hisAnc_reflK
      isAnc_parent := hisAnc_parentK
      rootOf := rootOfK
      rootOf_isRoot := hrootOf_isRootK
      rootOf_anc := hrootOf_ancK
      root_acyclic := fun i hne => by
        have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
        rcases hsp with ⟨p, hp, e, hsrc, hdst, _⟩ | ⟨e, _, hsrc, hdst, _⟩
        · exfalso; apply hne
          change rootOfK (leafK (allArcs[i.1]'i.isLt).1) = rootOfK (leafK (allArcs[i.1]'i.isLt).2.1)
          dsimp only [rootOfK]; rw [htoPH_leaf, htoPH_leaf, hsrc, hdst, holdState_inAtom, holdState_inAtom]
          rw [((PH.atomEquiv p hp).symm _).2, ((PH.atomEquiv p hp).symm _).2]
        · have hr1 : toPHNode (rootOfK (leafK (D'.src i))) = PH.rootOf (PH.partLeaf (PH.partOf (D.src e))) := by
            dsimp only [rootOfK]; rw [htoPH_lift, htoPH_leaf]
            change PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).1))) = _
            rw [hsrc]
          have hr2 : toPHNode (rootOfK (leafK (D'.dst i))) = PH.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by
            dsimp only [rootOfK]; rw [htoPH_lift, htoPH_leaf]
            change PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1))) = _
            rw [hdst, holdState_nativeCopy]
          have hne_ph : PH.rootOf (PH.partLeaf (PH.partOf (D.src e))) ≠ PH.rootOf (PH.partLeaf (PH.partOf (D.dst e))) := by
            intro he; apply hne; dsimp only [rootOfK]; rw [htoPH_leaf, htoPH_leaf]
            change liftPHNode (PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).1)))) =
              liftPHNode (PH.rootOf (PH.partLeaf (PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1))))
            rw [hsrc, hdst, holdState_nativeCopy, he]
          change PH.rootRank (toPHNode (rootOfK (leafK (D'.src i)))) < PH.rootRank (toPHNode (rootOfK (leafK (D'.dst i))))
          rw [hr1, hr2]
          exact PH.root_acyclic e hne_ph
      light_acyclic := fun C c1 c2 i hInt hc1 hc2 hne ha1 ha2 hlt => by
        cases hC : fromK C with
        | inl u =>
          have hCeq : C = liftPHNode u.1 := by
            rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hC])
          have hch_ph : ∀ ch : Fin K', parentK ch = some C →
              PH.parent (toPHNode ch) = some u.1 ∧ ch = liftPHNode (toPHNode ch) := by
            intro ch hch; dsimp only [parentK] at hch
            cases hfc : fromK ch with
            | inl v =>
              rw [hfc] at hch; cases hp : PH.parent v.1 with
              | none => simp [hp] at hch
              | some p =>
                simp only [hp, Option.map_some, Option.some.injEq] at hch
                have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                simp only [toPHNode, hfc]; rw [hliff_int v.1 v.2]
                exact eqvK.symm.injective (by simp [fromK, toK, hfc])
            | inr r =>
              cases r with
              | inl sp =>
                rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                  refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                  simp only [toPHNode, hfc]; rw [hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
                  exact eqvK.symm.injective (by simp [fromK, toK, hfc])
              | inr pv =>
                rcases pv with ⟨ap, v⟩
                rw [hfc] at hch; dsimp only at hch
                cases hv : (cap ap.1 ap.2).H.parent v with
                | none =>
                  rw [hv] at hch; cases hp : PH.parent (PH.partLeaf ap.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                    have hvr := hcap_root_eq ap.1 ap.2 v hv
                    refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                    simp only [toPHNode, hfc]; rw [hliff_part ap.1, dif_pos ap.2, ← hvr]
                    exact eqvK.symm.injective (by dsimp only [fromK, toK] at hfc ⊢; rw [hfc, Equiv.symm_apply_apply])
                | some q =>
                  rw [hv] at hch; have := eqvK.injective ((Option.some.inj hch).trans (by rw [hCeq, hliff_int u.1 u.2]))
                  cases this
          obtain ⟨hp1, h1eq⟩ := hch_ph c1 hc1
          obtain ⟨hp2, h2eq⟩ := hch_ph c2 hc2
          have hne_ph : toPHNode c1 ≠ toPHNode c2 := fun he => hne (by rw [h1eq, h2eq, he])
          have ha1' : PH.isAnc (toPHNode c1) (PH.partLeaf (PH.partOf (oldState (D'.src i)))) := by
            rw [← htoPH_leaf]; exact htoPH_anc c1 _ ha1
          have ha2' : PH.isAnc (toPHNode c2) (PH.partLeaf (PH.partOf (oldState (D'.dst i)))) := by
            rw [← htoPH_leaf]; exact htoPH_anc c2 _ ha2
          have hht : heightK C = PH.height u.1 := by simp [heightK, hC]
          rw [hht] at hlt
          have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
          rcases hsp with ⟨p, hp, e, hsrc, hdst, _⟩ | ⟨e, _, hsrc, hdst, hlen⟩
          · exfalso
            have hp_eq : PH.partOf (oldState (D'.src i)) = PH.partOf (oldState (D'.dst i)) := by
              change PH.partOf (oldState (allArcs[i.1]'i.isLt).1) = PH.partOf (oldState (allArcs[i.1]'i.isLt).2.1)
              rw [hsrc, hdst, holdState_inAtom, holdState_inAtom,
                ((PH.atomEquiv p hp).symm _).2, ((PH.atomEquiv p hp).symm _).2]
            rw [hp_eq] at ha1'
            -- Both `toPHNode c1` and `toPHNode c2` are children of `u.1` and ancestors of the SAME `partLeaf`: impossible!
            have hd1 := PH.depth_child _ _ hp1
            have hd2 := PH.depth_child _ _ hp2
            -- Build a tiny `ParentAnc` proof on `PH`:
            have hpa : ∀ a w : Fin PH.K, PH.isAnc a w → ParentAnc PH.parent a w := by
              intro a w h
              have hgen : ∀ d (v : Fin PH.K), PH.depth v = d → PH.isAnc a v → ParentAnc PH.parent a v := by
                intro d; induction d with
                | zero =>
                  intro v hv hav; cases hpv : PH.parent v with
                  | none => rw [PH.isAnc_root v a hpv hav]; exact Relation.ReflTransGen.refl
                  | some q => have := PH.depth_child v q hpv; omega
                | succ d ih =>
                  intro v hv hav; cases hpv : PH.parent v with
                  | none => have := PH.depth_root v hpv; omega
                  | some q =>
                    rcases (PH.isAnc_parent v q hpv a).mp hav with rfl | haq
                    · exact Relation.ReflTransGen.refl
                    · exact Relation.ReflTransGen.tail (ih q (by have := PH.depth_child v q hpv; omega) haq) hpv
              exact hgen _ w rfl h
            have huniq : ∀ (a b w : Fin PH.K), ParentAnc PH.parent a w → ParentAnc PH.parent b w →
                PH.depth a = PH.depth b → a = b := by
              intro a b w h1 h2 hdeq
              have hgen : ∀ k (x y z : Fin PH.K), ParentAnc PH.parent x z → ParentAnc PH.parent y z →
                  PH.depth x = PH.depth y → PH.depth z - PH.depth x = k → x = y := by
                intro k; induction k with
                | zero =>
                  intro x y z hx hy hxy hk
                  have hdx : PH.depth x ≤ PH.depth z := by
                    clear hy hxy hk; induction hx with
                    | refl => exact le_refl _
                    | @tail r s _ hrs ih => have := PH.depth_child s r hrs; omega
                  have hxeq : x = z := by
                    cases hx with
                    | refl => rfl
                    | @tail r _ hxr hrz =>
                      have : PH.depth x ≤ PH.depth r := by
                        clear hrz hdx hy hxy hk; induction hxr with
                        | refl => exact le_refl _
                        | @tail p q _ hpq ih => have := PH.depth_child q p hpq; omega
                      have := PH.depth_child z r hrz; omega
                  have hyeq : y = z := by
                    cases hy with
                    | refl => rfl
                    | @tail r _ hyr hrz =>
                      have : PH.depth y ≤ PH.depth r := by
                        clear hrz hdx hx hxy hk hxeq; induction hyr with
                        | refl => exact le_refl _
                        | @tail p q _ hpq ih => have := PH.depth_child q p hpq; omega
                      have := PH.depth_child z r hrz; omega
                  exact hxeq.trans hyeq.symm
                | succ k ih =>
                  intro x y z hx hy hxy hk
                  cases hx with
                  | refl => omega
                  | @tail r1 _ hxr1 hr1z =>
                    cases hy with
                    | refl => omega
                    | @tail r2 _ hyr2 hr2z =>
                      rw [hr1z] at hr2z; cases hr2z
                      have := PH.depth_child z r1 hr1z
                      exact ih x y r1 hxr1 hyr2 hxy (by omega)
              exact hgen _ a b w h1 h2 hdeq rfl
            exact hne_ph (huniq _ _ _ (hpa _ _ ha1') (hpa _ _ ha2') (by omega))
          · change oldState (D'.src i) = D.src e at hsrc
            have hdst' : oldState (D'.dst i) = D.dst e := by
              change oldState (allArcs[i.1]'i.isLt).2.1 = D.dst e; rw [hdst, holdState_nativeCopy]
            rw [hsrc] at ha1'; rw [hdst'] at ha2'
            have hlt' : D.len e < PH.height u.1 := by
              change (allArcs[i.1]'i.isLt).2.2 < PH.height u.1 at hlt; rwa [hlen] at hlt
            have hcr := PH.light_acyclic u.1 (toPHNode c1) (toPHNode c2) e u.2 hp1 hp2 hne_ph ha1' ha2' hlt'
            simpa [childRankK, hC] using hcr
        | inr r =>
          cases r with
          | inl _ => simp [isIntK, hC] at hInt
          | inr pv =>
            rcases pv with ⟨ap, v⟩
            have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hC] using hInt
            have hCeq : C = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
              eqvK.symm.injective (by simp [fromK, toK, hC])
            have hch_cap : ∀ ch : Fin K', parentK ch = some C →
                ∃ q : Fin (cap ap.1 ap.2).H.K, ch = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧
                  (cap ap.1 ap.2).H.parent q = some v := by
              intro ch hch; dsimp only [parentK] at hch
              cases hfc : fromK ch with
              | inl u =>
                rw [hfc] at hch; cases hp : PH.parent u.1 with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  rw [hliff_int p (hparent_isInt u.1 p hp)] at hch
                  cases eqvK.injective (hch.trans hCeq)
              | inr r2 =>
                cases r2 with
                | inl sp =>
                  rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    rw [hliff_int p (hparent_isInt _ p hp)] at hch
                    cases eqvK.injective (hch.trans hCeq)
                | inr pq =>
                  rcases pq with ⟨ap2, q⟩
                  rw [hfc] at hch; dsimp only at hch
                  cases hq : (cap ap2.1 ap2.2).H.parent q with
                  | none =>
                    rw [hq] at hch; cases hp : PH.parent (PH.partLeaf ap2.1) with
                    | none => simp [hp] at hch
                    | some p =>
                      simp only [hp, Option.map_some, Option.some.injEq] at hch
                      rw [hliff_int p (hparent_isInt _ p hp)] at hch
                      cases eqvK.injective (hch.trans hCeq)
                  | some qpar =>
                    rw [hq] at hch
                    have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective ((Option.some.inj hch).trans hCeq)))
                    have hap : ap2 = ap := congrArg Sigma.fst h2
                    subst hap
                    have hqv : qpar = v := eq_of_heq (Sigma.mk.inj h2).2
                    subst hqv
                    exact ⟨q, eqvK.symm.injective (by simp [fromK, toK, hfc]), hq⟩
            obtain ⟨q1, hq1_eq, hq1_p⟩ := hch_cap c1 hc1
            obtain ⟨q2, hq2_eq, hq2_p⟩ := hch_cap c2 hc2
            have hq12_ne : q1 ≠ q2 := fun he => hne (by rw [hq1_eq, hq2_eq, he])
            obtain ⟨l1, hl1_eq, hq1_anc⟩ := hatom_anc_implies ap q1 (leafK (D'.src i)) (hq1_eq ▸ ha1)
            obtain ⟨l2, hl2_eq, hq2_anc⟩ := hatom_anc_implies ap q2 (leafK (D'.dst i)) (hq2_eq ▸ ha2)
            have hht : heightK C = (cap ap.1 ap.2).H.height v := by simp [heightK, hC]
            rw [hht] at hlt
            have hsp := (hallArcs_spec _ (List.getElem_mem i.isLt)).2.2
            rcases hsp with ⟨p, hp, e, hsrc, hdst, hlen⟩ | ⟨e, hout, hsrc, hdst, _⟩
            · have hsrc' : D'.src i = inAtomState p hp ((cap p hp).D.src e) := hsrc
              have hdst' : D'.dst i = inAtomState p hp ((cap p hp).D.dst e) := hdst
              rw [hsrc', hleaf_inAtom] at hl1_eq
              rw [hdst', hleaf_inAtom] at hl2_eq
              have h1 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hl1_eq))
              have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective hl2_eq))
              have hap : (⟨p, hp⟩ : AtomPart) = ap := congrArg Sigma.fst h1
              subst hap
              have hl1' : (cap p hp).H.leaf ((cap p hp).D.src e) = l1 := eq_of_heq (Sigma.mk.inj h1).2
              have hl2' : (cap p hp).H.leaf ((cap p hp).D.dst e) = l2 := eq_of_heq (Sigma.mk.inj h2).2
              rw [← hl1'] at hq1_anc; rw [← hl2'] at hq2_anc
              have hlt' : (cap p hp).D.len e < (cap p hp).H.height v := by
                change (allArcs[i.1]'i.isLt).2.2 < _ at hlt; rwa [hlen] at hlt
              have hcr := (cap p hp).H.light_acyclic v q1 q2 e hv_int hq1_p hq2_p hq12_ne hq1_anc hq2_anc hlt'
              simpa [childRankK, hC, hq1_eq, hq2_eq, fromK, toK] using hcr
            · exfalso
              -- Both endpoints of `i` are in atom `ap.1`, contradicting `isOutsideArc e = true`!
              have hp1 : PH.partOf (D.src e) = ap.1 := by
                rw [← hsrc]
                have h1 : toPHNode (leafK (D'.src i)) = PH.partLeaf (PH.partOf (oldState (D'.src i))) := htoPH_leaf _
                rw [hl1_eq] at h1; simp only [toPHNode, fromK, toK, Equiv.symm_apply_apply] at h1
                exact (PH.partLeaf_inj h1).symm
              have hp2 : PH.partOf (D.dst e) = ap.1 := by
                have hdst' : oldState (D'.dst i) = D.dst e := by
                  change oldState (allArcs[i.1]'i.isLt).2.1 = D.dst e; rw [hdst, holdState_nativeCopy]
                rw [← hdst']
                have h1 : toPHNode (leafK (D'.dst i)) = PH.partLeaf (PH.partOf (oldState (D'.dst i))) := htoPH_leaf _
                rw [hl2_eq] at h1; simp only [toPHNode, fromK, toK, Equiv.symm_apply_apply] at h1
                exact (PH.partLeaf_inj h1).symm
              simp [isOutsideArc, hp1, hp2, ap.2] at hout
      children_connected := fun C hInt c1 c2 hc1 hc2 => by
        cases hC : fromK C with
        | inl u =>
          have hCeq : C = liftPHNode u.1 := by
            rw [hliff_int u.1 u.2]; exact eqvK.symm.injective (by simp [fromK, toK, hC])
          have hch_ph : ∀ ch : Fin K', parentK ch = some C →
              PH.parent (toPHNode ch) = some u.1 ∧ ch = liftPHNode (toPHNode ch) := by
            intro ch hch; dsimp only [parentK] at hch
            cases hfc : fromK ch with
            | inl v =>
              rw [hfc] at hch; cases hp : PH.parent v.1 with
              | none => simp [hp] at hch
              | some p =>
                simp only [hp, Option.map_some, Option.some.injEq] at hch
                have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                simp only [toPHNode, hfc]; rw [hliff_int v.1 v.2]
                exact eqvK.symm.injective (by simp [fromK, toK, hfc])
            | inr r =>
              cases r with
              | inl sp =>
                rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                  refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                  simp only [toPHNode, hfc]; rw [hliff_part sp.1, dif_neg (by rw [sp.2]; decide)]
                  exact eqvK.symm.injective (by simp [fromK, toK, hfc])
              | inr pv =>
                rcases pv with ⟨ap, v⟩
                rw [hfc] at hch; dsimp only at hch
                cases hv : (cap ap.1 ap.2).H.parent v with
                | none =>
                  rw [hv] at hch; cases hp : PH.parent (PH.partLeaf ap.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    have hpu : p = u.1 := hlift_inj (hch.trans hCeq)
                    have hvr := hcap_root_eq ap.1 ap.2 v hv
                    refine ⟨by simp [toPHNode, hfc, hp, hpu], ?_⟩
                    simp only [toPHNode, hfc]; rw [hliff_part ap.1, dif_pos ap.2, ← hvr]
                    exact eqvK.symm.injective (by dsimp only [fromK, toK] at hfc ⊢; rw [hfc, Equiv.symm_apply_apply])
                | some q =>
                  rw [hv] at hch; have := eqvK.injective ((Option.some.inj hch).trans (by rw [hCeq, hliff_int u.1 u.2]))
                  cases this
          obtain ⟨hp1, h1eq⟩ := hch_ph c1 hc1
          obtain ⟨hp2, h2eq⟩ := hch_ph c2 hc2
          have hconn := PH.children_connected u.1 u.2 (toPHNode c1) (toPHNode c2) hp1 hp2
          have hht : heightK C = PH.height u.1 := by simp [heightK, hC]
          have hgen : ∀ a b : Fin PH.K,
              Relation.ReflTransGen
                (fun a b : Fin PH.K =>
                  PH.parent a = some u.1 ∧ PH.parent b = some u.1 ∧
                  ∃ lk ∈ PH.links, lk.weight ≤ PH.c0 * PH.height u.1 ∧
                    ((PH.isAnc a (PH.partLeaf (PH.partOf lk.x)) ∧ PH.isAnc b (PH.partLeaf (PH.partOf lk.y))) ∨
                     (PH.isAnc b (PH.partLeaf (PH.partOf lk.x)) ∧ PH.isAnc a (PH.partLeaf (PH.partOf lk.y))))) a b →
              Relation.ReflTransGen
                (fun a b : Fin K' =>
                  parentK a = some C ∧ parentK b = some C ∧
                  ∃ lk ∈ allLinksK, lk.weight ≤ PH.c0 * heightK C ∧
                    ((isAncK a (leafK lk.x) ∧ isAncK b (leafK lk.y)) ∨
                     (isAncK b (leafK lk.x) ∧ isAncK a (leafK lk.y))))
                (liftPHNode a) (liftPHNode b) := by
            intro a b h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha_p, hb_p, lk, hlk_mem, hlk_w, hor⟩ := hab
              refine Relation.ReflTransGen.tail ih ⟨?_, ?_, liftPHLink lk,
                List.mem_append_left _ (List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩), ?_, ?_⟩
              · rw [hparent_lift, ha_p]; simp only [Option.map_some, hCeq]
              · rw [hparent_lift, hb_p]; simp only [Option.map_some, hCeq]
              · rw [hht]; exact hlk_w
              · have hlift_anc : ∀ (c : Fin PH.K) (x : Fin D.N),
                    PH.isAnc c (PH.partLeaf (PH.partOf x)) → isAncK (liftPHNode c) (leafK (nativeCopy x)) := by
                  intro c x hanc
                  have h1 := hPH_anc_to_K c _ hanc
                  have h2 := hlift_part_anc_leaf (nativeCopy x)
                  rw [holdState_nativeCopy x] at h2
                  exact Relation.ReflTransGen.trans h1 h2
                rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨hlift_anc a lk.x h1, hlift_anc b lk.y h2⟩
                · exact Or.inr ⟨hlift_anc b lk.x h1, hlift_anc a lk.y h2⟩
          rw [h1eq, h2eq]
          exact hgen _ _ hconn
        | inr r =>
          cases r with
          | inl _ => simp [isIntK, hC] at hInt
          | inr pv =>
            rcases pv with ⟨ap, v⟩
            have hv_int : (cap ap.1 ap.2).H.isInternal v = true := by simpa [isIntK, hC] using hInt
            have hCeq : C = toK (Sum.inr (Sum.inr ⟨ap, v⟩)) :=
              eqvK.symm.injective (by simp [fromK, toK, hC])
            have hch_cap : ∀ ch : Fin K', parentK ch = some C →
                ∃ q : Fin (cap ap.1 ap.2).H.K, ch = toK (Sum.inr (Sum.inr ⟨ap, q⟩)) ∧
                  (cap ap.1 ap.2).H.parent q = some v := by
              intro ch hch; dsimp only [parentK] at hch
              cases hfc : fromK ch with
              | inl u =>
                rw [hfc] at hch; cases hp : PH.parent u.1 with
                | none => simp [hp] at hch
                | some p =>
                  simp only [hp, Option.map_some, Option.some.injEq] at hch
                  rw [hliff_int p (hparent_isInt u.1 p hp)] at hch
                  cases eqvK.injective (hch.trans hCeq)
              | inr r2 =>
                cases r2 with
                | inl sp =>
                  rw [hfc] at hch; cases hp : PH.parent (PH.partLeaf sp.1) with
                  | none => simp [hp] at hch
                  | some p =>
                    simp only [hp, Option.map_some, Option.some.injEq] at hch
                    rw [hliff_int p (hparent_isInt _ p hp)] at hch
                    cases eqvK.injective (hch.trans hCeq)
                | inr pq =>
                  rcases pq with ⟨ap2, q⟩
                  rw [hfc] at hch; dsimp only at hch
                  cases hq : (cap ap2.1 ap2.2).H.parent q with
                  | none =>
                    rw [hq] at hch; cases hp : PH.parent (PH.partLeaf ap2.1) with
                    | none => simp [hp] at hch
                    | some p =>
                      simp only [hp, Option.map_some, Option.some.injEq] at hch
                      rw [hliff_int p (hparent_isInt _ p hp)] at hch
                      cases eqvK.injective (hch.trans hCeq)
                  | some qpar =>
                    rw [hq] at hch
                    have h2 := Sum.inr.inj (Sum.inr.inj (eqvK.injective ((Option.some.inj hch).trans hCeq)))
                    have hap : ap2 = ap := congrArg Sigma.fst h2
                    subst hap
                    have hqv : qpar = v := eq_of_heq (Sigma.mk.inj h2).2
                    subst hqv
                    exact ⟨q, eqvK.symm.injective (by simp [fromK, toK, hfc]), hq⟩
            obtain ⟨q1, hq1_eq, hq1_p⟩ := hch_cap c1 hc1
            obtain ⟨q2, hq2_eq, hq2_p⟩ := hch_cap c2 hc2
            have hconn := (cap ap.1 ap.2).H.children_connected v hv_int q1 q2 hq1_p hq2_p
            have hht : heightK C = (cap ap.1 ap.2).H.height v := by simp [heightK, hC]
            rw [hq1_eq, hq2_eq]
            clear hc1 hc2 hq1_eq hq2_eq hq1_p hq2_p
            induction hconn with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b _ hab ih =>
              obtain ⟨ha_p, hb_p, lk, hlk_mem, hlk_w, hor⟩ := hab
              refine Relation.ReflTransGen.tail ih ⟨?_, ?_, liftAtomLink ap lk,
                List.mem_append_right _ (List.mem_flatMap.mpr ⟨ap.1, List.mem_finRange ap.1,
                  by rw [dif_pos ap.2]; exact List.mem_map.mpr ⟨lk, hlk_mem, rfl⟩⟩), ?_, ?_⟩
              · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [ha_p]; dsimp only; rw [hCeq]
              · dsimp only [parentK, fromK, toK]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hb_p]; dsimp only; rw [hCeq]
              · rw [hht]
                have hpos := (cap ap.1 ap.2).H.height_pos v hv_int
                rw [(cap ap.1 ap.2).c0_eq] at hlk_w
                exact hlk_w.trans (mul_le_mul_of_nonneg_right PH.c0_ge_two (le_of_lt hpos))
              · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left
                  change isAncK _ (leafK (inAtomState ap.1 ap.2 lk.x)) ∧ isAncK _ (leafK (inAtomState ap.1 ap.2 lk.y))
                  rw [hleaf_inAtom, hleaf_inAtom]
                  exact ⟨hcap_anc_to_K ap a _ h1, hcap_anc_to_K ap b _ h2⟩
                · right
                  change isAncK _ (leafK (inAtomState ap.1 ap.2 lk.x)) ∧ isAncK _ (leafK (inAtomState ap.1 ap.2 lk.y))
                  rw [hleaf_inAtom, hleaf_inAtom]
                  exact ⟨hcap_anc_to_K ap b _ h1, hcap_anc_to_K ap a _ h2⟩ }
  -- 4. **Lemma 5.14 (`lem:splice`)**: tight walk splicing through any number of atoms!
  have hlift_atom_walk : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true)
      {a b : Fin (cap p hp).D.N} (q : (cap p hp).D.Walk a b),
      ∃ q' : D'.Walk (inAtomState p hp a) (inAtomState p hp b), q'.len = q.len := by
    intro p hp a b q
    induction q with
    | nil _ => exact ⟨.nil _, rfl⟩
    | @cons x y z e hs hd rest ih =>
      obtain ⟨q', hq'⟩ := ih
      have hmem : (inAtomState p hp x, inAtomState p hp y, (cap p hp).D.len e) ∈ allArcs := by
        have hi : (inAtomState p hp x, inAtomState p hp y, (cap p hp).D.len e) ∈ intArcList := by
          rw [hintEq]
          refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
          dsimp only [intArcF]
          rw [dif_pos hp]
          exact List.mem_map.mpr ⟨e, List.mem_finRange e, by rw [hs, hd]⟩
        exact List.mem_append_left _ hi
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      let e' : Fin D'.M := ⟨idx, hidx⟩
      have hsrc' : D'.src e' = inAtomState p hp x := by change (allArcs[idx]'hidx).1 = _; rw [heq]
      have hdst' : D'.dst e' = inAtomState p hp y := by change (allArcs[idx]'hidx).2.1 = _; rw [heq]
      have hlen' : D'.len e' = (cap p hp).D.len e := by change (allArcs[idx]'hidx).2.2 = _; rw [heq]
      exact ⟨.cons e' hsrc' hdst' q', by simp only [StateGraph.Walk.len, hlen', hq']⟩
  have hlift_out_arc : ∀ (e : Fin D.M) (hout : isOutsideArc e = true) (x' : Fin D'.N)
      (hx' : oldState x' = D.src e),
      ∃ e' : Fin D'.M, D'.src e' = x' ∧ D'.dst e' = nativeCopy (D.dst e) ∧ D'.len e' = D.len e := by
    intro e hout x' hx'
    have hmem : (x', nativeCopy (D.dst e), D.len e) ∈ allArcs := by
      have ho : (x', nativeCopy (D.dst e), D.len e) ∈ outArcList := by
        rw [houtEq]
        refine List.mem_flatMap.mpr ⟨e, List.mem_finRange e, ?_⟩
        rw [if_pos hout]
        exact List.mem_map.mpr ⟨x', List.mem_filter.mpr ⟨List.mem_finRange x', decide_eq_true hx'⟩, rfl⟩
      exact List.mem_append_right _ ho
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨⟨idx, hidx⟩, ?_, ?_, ?_⟩
    · change (allArcs[idx]'hidx).1 = _; rw [heq]
    · change (allArcs[idx]'hidx).2.1 = _; rw [heq]
    · change (allArcs[idx]'hidx).2.2 = _; rw [heq]
  have hinternal_dist_le : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true)
      {a b : Fin D.N} (w : D.Walk a b) (ha : PH.partOf a = p) (hb : PH.partOf b = p),
      StateWalkAllArcs (fun e => PH.partOf (D.src e) = p ∧ PH.partOf (D.dst e) = p) w →
      (PH.atom p hp).graph.toMultigraph.dist (PH.atomEquiv p hp ⟨a, ha⟩) (PH.atomEquiv p hp ⟨b, hb⟩) ≤
        (w.len : WithTop ℝ) := by
    intro p hp a b w
    induction w with
    | nil a =>
      intro ha hb _
      have heq : (⟨a, ha⟩ : { x : Fin D.N // PH.partOf x = p }) = ⟨a, hb⟩ := rfl
      rw [heq]; simp only [StateGraph.Walk.len]; rw [(PH.atom p hp).graph.toMultigraph.dist_self]
    | @cons x y z e hs hd rest ih =>
      intro hx hz ⟨⟨hse, hde⟩, hrest⟩
      have hy : PH.partOf y = p := hd ▸ hde
      simp only [StateGraph.Walk.len, WithTop.coe_add]
      have h1 : (PH.atom p hp).graph.toMultigraph.dist
          (PH.atomEquiv p hp ⟨x, hx⟩) (PH.atomEquiv p hp ⟨y, hy⟩) ≤ (D.len e : WithTop ℝ) := by
        have hstep := PH.atom_internal_arc_ge p hp e hse hde
        have hxs : (⟨D.src e, hse⟩ : { v : Fin D.N // PH.partOf v = p }) = ⟨x, hx⟩ := Subtype.ext hs
        have hyd : (⟨D.dst e, hde⟩ : { v : Fin D.N // PH.partOf v = p }) = ⟨y, hy⟩ := Subtype.ext hd
        rwa [hxs, hyd] at hstep
      exact ((PH.atom p hp).graph.toMultigraph.dist_triangle _ _ _).trans (add_le_add h1 (ih hy hz hrest))
  have hsplice_walk : ∀ (sources : List (Fin phys.n × ℝ)) {x0 y : Fin D.N} {d0 : ℝ}
      (w : D.Walk x0 y),
      (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
      ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
      ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len := by
    intro sources
    have hgen : ∀ (m : ℕ) {x0 y : Fin D.N} {d0 : ℝ} (w : D.Walk x0 y),
        w.edges ≤ m →
        (d0 : WithTop ℝ) = targetDist phys sources (D.proj x0) →
        ((d0 + w.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) →
        ∃ y' : Fin D'.N, oldState y' = y ∧ ∃ w' : D'.Walk (nativeCopy x0) y', w'.len = w.len := by
      intro m
      induction m with
      | zero =>
        intro x0 y d0 w hm _ _
        cases w with
        | nil _ => exact ⟨nativeCopy x0, holdState_nativeCopy x0, .nil _, rfl⟩
        | cons _ _ _ _ => simp [StateGraph.Walk.edges] at hm
      | succ m ih =>
        intro x0 y d0 w hm hx0 hy
        cases w with
        | nil _ => exact ⟨nativeCopy x0, holdState_nativeCopy x0, .nil _, rfl⟩
        | @cons _ b _ e hs hd rest =>
          set p := PH.partOf x0
          by_cases hp : PH.isAtom p = true
          · -- `x0` lies in replaceable atom `p`: split at maximal prefix inside `p`!
            obtain ⟨u, w_in, w_out, hu_p, hlen_sp, hed_sp, hall_in, htail⟩ :=
              splitWalkInPart PH.partOf p (StateGraph.Walk.cons e hs hd rest) rfl
            -- Prefix tightness at `u`:
            have hu_tight : ((d0 + w_in.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj u) := by
              apply prefix_tight_of_split sources w_in w_out hx0
              rwa [← hlen_sp]
            -- Internal piece `w_in` from `x0` to `u` must have length = internal distance in `atom p hp`!
            let sH := PH.atomEquiv p hp ⟨x0, rfl⟩
            let tH := PH.atomEquiv p hp ⟨u, hu_p⟩
            have hdist_le : (PH.atom p hp).graph.toMultigraph.dist sH tH ≤ (w_in.len : WithTop ℝ) :=
              hinternal_dist_le p hp w_in rfl hu_p hall_in
            obtain ⟨dg, hdg, _, ⟨g, hglen⟩, hg_geo⟩ :=
              (PH.atom p hp).graph.toMultigraph.dist_eq_coe_of_reachable ((PH.atom p hp).graph.connected sH tH)
            have hglen_le : g.len ≤ w_in.len := by
              rw [hdg, ← hglen] at hdist_le; exact WithTop.coe_le_coe.mp hdist_le
            have hw_in_le : w_in.len ≤ g.len := by
              have hphys_g : phys.dist (D.proj x0) (D.proj u) ≤ (g.len : WithTop ℝ) := by
                have h1 := PH.atom_proj_eq p hp ⟨x0, rfl⟩
                have h2 := PH.atom_proj_eq p hp ⟨u, hu_p⟩
                rw [h1, h2]; exact (PH.atom p hp).walk_phys_dist_le g
              have htri := targetDist_le_add_dist phys sources (D.proj x0) (D.proj u)
              have hle : targetDist phys sources (D.proj u) ≤ (d0 : WithTop ℝ) + (g.len : WithTop ℝ) :=
                htri.trans (add_le_add (le_of_eq hx0.symm) hphys_g)
              rw [← hu_tight, ← WithTop.coe_add] at hle
              linarith [WithTop.coe_le_coe.mp hle]
            have hglen_eq : g.len = w_in.len := le_antisymm hglen_le hw_in_le
            have hg_is_geo : ∀ q : (PH.atom p hp).graph.toMultigraph.Walk sH tH, g.len ≤ q.len := fun q => by
              have h1 := (PH.atom p hp).graph.toMultigraph.dist_le_walk q
              rw [hdg, ← hglen] at h1; exact WithTop.coe_le_coe.mp h1
            obtain ⟨u_loc, hu_loc_proj, q_loc, hq_loc_len⟩ := (cap p hp).geodesic_realized sH tH g hg_is_geo
            obtain ⟨w_in', hw_in'_len⟩ := hlift_atom_walk p hp q_loc
            have hnat_eq : nativeCopy x0 = inAtomState p hp ((cap p hp).nativeEntry sH) := by
              dsimp only [nativeCopy]; rw [dif_pos hp]
            have hu'_old : oldState (inAtomState p hp u_loc) = u := by
              rw [holdState_inAtom, hu_loc_proj, Equiv.symm_apply_apply]
            have hw_in'_len' : w_in'.len = w_in.len := hw_in'_len.trans (hq_loc_len.trans hglen_eq)
            have hcast_len : ∀ {a b c : Fin D'.N} (heq : a = b) (q : D'.Walk a c),
                (heq ▸ q : D'.Walk b c).len = q.len := by rintro _ _ _ rfl _; rfl
            rcases htail with ⟨hed0, rfl⟩ | ⟨v, e_ex, hs_ex, hd_ex, rest', hv_ne, hout_len, hrest'_ed⟩
            · -- Suffix is empty (`u = y`):
              have hw_out_len : w_out.len = 0 := by
                cases w_out with
                | nil _ => rfl
                | cons _ _ _ _ => simp [StateGraph.Walk.edges] at hed0
              refine ⟨inAtomState p hp u_loc, hu'_old, hnat_eq.symm ▸ w_in', ?_⟩
              rw [hcast_len hnat_eq.symm w_in', hw_in'_len', hlen_sp, hw_out_len, add_zero]
            · -- Suffix starts with exit arc `e_ex` from `u` to `v` (`PH.partOf v ≠ p`), then `rest'`:
              have hout_ex : isOutsideArc e_ex = true := by
                dsimp only [isOutsideArc]
                have hne : PH.partOf (D.src e_ex) ≠ PH.partOf (D.dst e_ex) := by
                  rw [hs_ex, hd_ex, hu_p]; exact Ne.symm hv_ne
                simp [hne]
              obtain ⟨e_ex', hs_ex', hd_ex', hlen_ex'⟩ := hlift_out_arc e_ex hout_ex (inAtomState p hp u_loc)
                (hu'_old.trans hs_ex.symm)
              have hv_tight : (((d0 + w_in.len) + D.len e_ex : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj v) := by
                have h1 : ((d0 + w_in.len + (D.len e_ex + rest'.len) : ℝ) : WithTop ℝ) =
                    targetDist phys sources (D.proj y) := by
                  rw [← hout_len, add_assoc, ← hlen_sp]; exact hy
                have h2 := prefix_tight_of_split sources (StateGraph.Walk.cons e_ex hs_ex hd_ex (.nil v)) rest' hu_tight
                  (by simpa [StateGraph.Walk.len] using h1)
                simpa [StateGraph.Walk.len] using h2
              have hy_rest : ((((d0 + w_in.len + D.len e_ex) + rest'.len : ℝ) : WithTop ℝ)) =
                  targetDist phys sources (D.proj y) := by
                have : (d0 + w_in.len + D.len e_ex) + rest'.len = d0 + (w_in.len + (D.len e_ex + rest'.len)) := by ring
                rw [this, ← hout_len, ← hlen_sp]; exact hy
              have hrest'_le : rest'.edges ≤ m := by
                have : (StateGraph.Walk.cons e hs hd rest).edges = rest.edges + 1 := rfl
                omega
              obtain ⟨y', hy'_old, w_rest', hw_rest'_len⟩ := ih rest' hrest'_le hv_tight hy_rest
              let w_all : D'.Walk (nativeCopy x0) y' :=
                (hnat_eq.symm ▸ w_in').append (.cons e_ex' hs_ex' (hd_ex'.trans (congrArg nativeCopy hd_ex)) w_rest')
              refine ⟨y', hy'_old, w_all, ?_⟩
              simp only [w_all, StateGraph.Walk.len_append, StateGraph.Walk.len, hcast_len hnat_eq.symm w_in',
                hw_in'_len', hlen_ex', hw_rest'_len]
              rw [← hout_len]; exact hlen_sp.symm
          · -- `x0` lies in a singleton part: first arc `e` is an outside arc!
            have hout_e : isOutsideArc e = true := by
              dsimp only [isOutsideArc]
              have hna : PH.isAtom (PH.partOf (D.src e)) = false := by rw [hs]; exact Bool.eq_false_iff.mpr hp
              simp [hna]
            obtain ⟨e', hs', hd', hlen'⟩ := hlift_out_arc e hout_e (nativeCopy x0)
              ((holdState_nativeCopy x0).trans hs.symm)
            have hb_tight : ((d0 + D.len e : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj b) := by
              have h2 := prefix_tight_of_split sources (.cons e hs hd (.nil b)) rest hx0
                (by simpa [StateGraph.Walk.len] using hy)
              simpa [StateGraph.Walk.len] using h2
            have hy_rest : (((d0 + D.len e) + rest.len : ℝ) : WithTop ℝ) = targetDist phys sources (D.proj y) := by
              have : (d0 + D.len e) + rest.len = d0 + (D.len e + rest.len) := by ring
              rw [this]; exact hy
            have hrest_le : rest.edges ≤ m := by simp [StateGraph.Walk.edges] at hm; omega
            obtain ⟨y', hy'_old, w_rest', hw_rest'_len⟩ := ih rest hrest_le hb_tight hy_rest
            refine ⟨y', hy'_old, .cons e' hs' (hd'.trans (congrArg nativeCopy hd)) w_rest', ?_⟩
            simp only [StateGraph.Walk.len, hlen', hw_rest'_len]
    exact fun {x0 y d0} w hx hy => hgen w.edges w (le_refl _) hx hy
  have hM'_le : allArcs.length ≤ 12 * D.M + 2 * D.N := by
    change (intArcList ++ outArcList).length ≤ 12 * D.M + 2 * D.N
    rw [List.length_append]; omega
  let trace : List Op := packSRun.trace ++ singListRun.trace ++ repInit.trace ++ repRun.trace ++
    intRun.trace ++ copiesRun.trace ++ outRun.trace ++ adjRun.trace ++ intListRun.trace ++
    intPackRun.trace ++ packHRun.trace ++ leafInit.trace ++ leafPartRun.trace
  have htrace : trace.length ≤ 120 * D.M + 220 * D.N := by
    have hK := PH.K_le_two_mul_numParts
    have hsc : ∀ {α β : Type} {n : ℕ} (key : α → Fin n) (value : α → β) (xs : List α)
        (out : Fin n → β), (scatterArray key value xs out).trace.length = 3 * xs.length :=
      fun key value xs out => scatterArray_cost key value xs out
    have hbk : ∀ {α β : Type} {n : ℕ} (src : α → Fin n) (dst : α → β) (xs : List α),
        (buildBuckets src dst xs).trace.length = n + 4 * xs.length :=
      fun src dst xs => buildBuckets_cost src dst xs
    have c1 : packSRun.trace.length ≤ 4 * PH.numParts + 5 * totalSpec szS := buildSigmaPacking_cost szS
    have hNtot : totalSpec szS = N' := packSRun.val.total_eq.symm
    have c2 : singListRun.trace.length ≤ 2 * D.N := by
      have h := filterMapTraced_cost (fun x : Fin D.N =>
        if h : PH.isAtom (PH.partOf x) = false then some (⟨x, h⟩ : SingState) else none) (List.finRange D.N)
      simp only [List.length_finRange] at h; exact h
    have c3 : repInit.trace.length = PH.numParts := initTableTraced_cost _ _
    have hsingLen : singListRun.val.length ≤ D.N := by
      change (filterMapTraced _ (List.finRange D.N)).val.length ≤ D.N
      rw [filterMapTraced_val]
      exact (List.length_filterMap_le _ _).trans (by simp)
    have c4 : repRun.trace.length = 3 * singListRun.val.length := hsc _ _ _ _
    have c5 : intRun.trace.length = 2 * PH.numParts + intArcList.length := by
      have h := flatMapTraced_cost 2 intArcF (List.finRange PH.numParts)
      rw [← hintEq] at h; simp only [List.length_finRange] at h; exact h
    have c6 : copiesRun.trace.length = D.N + 4 * N' := by
      rw [hbk]; simp
    have c7 : outRun.trace.length = 4 * D.M + outArcList.length := by
      have h := flatMapTraced_cost 4 outArcF (List.finRange D.M)
      have h' : outArcList = (List.finRange D.M).flatMap outArcF := flatMapTraced_val 4 outArcF _
      rw [← h'] at h; simp only [List.length_finRange] at h; exact h
    have c8 : adjRun.trace.length = N' + 4 * allArcs.length := by
      rw [hbk]; simp
    have c9 : intListRun.trace.length ≤ 2 * PH.K := filterTraced_finRange_cost _
    have c10 : intPackRun.trace.length ≤ 6 * PH.K := packVertices_filter_cost _ _
    have c11 : packHRun.trace.length ≤ 4 * PH.numParts + 5 * totalSpec szH := buildSigmaPacking_cost szH
    have hszH : totalSpec szH ≤ 2 * totalSpec szS := by
      apply totalSpec_le_two_mul
      intro p
      simp only [szH, szS, partBlockSize]
      split_ifs with hp
      · exact (cap p hp).H.K_le_two_mul_N
      · omega
    have c12 : leafInit.trace.length = PH.K := initTableTraced_cost _ _
    have c13 : leafPartRun.trace.length = 3 * PH.numParts := by rw [hsc]; simp
    have hint := hintArc_len
    have hout := houtArc_len
    simp only [trace, List.length_append]
    omega
  exact ⟨
    { val :=
        { D' := D'
          N_le := hN'_le
          M_le := hM'_le
          H' := H'
          c0_eq := rfl
          isAnc_root := hisAnc_rootK
          oldState := oldState
          proj_eq := fun _ => rfl
          nativeCopy := nativeCopy
          oldState_nativeCopy := holdState_nativeCopy
          splice_tight_walk := hsplice_walk
          no_underestimates := fun q' => q'.phys_dist_le }
      trace := trace }, htrace⟩

end Substitution

end SSSP.Local
