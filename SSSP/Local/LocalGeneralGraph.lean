import SSSP.Local.LocalSmallBranch

/-! # General branch of Algorithm 3: state graph, block scales, aligned and tiny components. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

/-! ## Section 3: General Branch (`N > 2 * (L N)^4`) — Local Scales, Alignment, Grids, Tiny `Y`, and Hierarchy -/

section GeneralBranch

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

/-! ### 3.1 Converting `RadialParams` to `StateGraph G.toMultigraph` -/

/-- The local radial state graph packaged as a `StateGraph G.toMultigraph`. -/
noncomputable def localStateGraph
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    StateGraph G.toMultigraph := by
  classical
  let P := localRadialParams G T D
  let eqv := localStateEquiv G T D
  let al := localArcList G T D
  exact
    { N := Fintype.card (StateVertex P)
      M := al.length
      src := fun i => eqv (al[i]).1
      dst := fun i => eqv (al[i]).2.1
      len := fun i => P.arcLen (al[i]).2.2
      len_nonneg := fun i => P.arcLen_nonneg _
      proj := fun u => P.statePhys (eqv.symm u)
      arc_feasible := fun i => by
        have hmem : al[i] ∈ localArcList G T D := List.getElem_mem i.isLt
        have harc : P.HasArc (al[i]).1 (al[i]).2.1 (al[i]).2.2 :=
          (mem_localArcList_iff G T D _ _ _).mp hmem
        let hwalk : P.StateWalk (al[i]).1 (al[i]).2.1 := .cons (al[i]).2.2 harc (.nil _)
        have hdist := G.toMultigraph.dist_le_walk (reducedWalkToOrig G T hwalk.project)
        rw [reducedWalkToOrig_len, hwalk.project_len] at hdist
        simp only [Equiv.symm_apply_apply]
        simpa [hwalk, RadialParams.StateWalk.len] using hdist
      outAdj := fun u => (List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)
      outAdj_mem := fun u i => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      outAdj_nodup := fun _ => (List.nodup_finRange _).filter _
      outAdj_sum_len := by
        have hcount : ∀ u : Fin (Fintype.card (StateVertex P)),
            ((List.finRange al.length).filter fun i => decide (eqv (al[i]).1 = u)).length =
            ∑ i : Fin al.length, if eqv (al[i]).1 = u then 1 else 0 := by
          intro u
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          rw [show ((List.finRange _).filter _).toFinset =
            Finset.univ.filter (fun i : Fin al.length => eqv (al[i]).1 = u) by
            ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]]
          rw [Finset.card_filter]
        simp_rw [hcount]; rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_fin al.length }

@[simp] theorem localStateGraph_N
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localStateGraph G T D).N = Fintype.card (StateVertex (localRadialParams G T D)) := rfl

@[simp] theorem localStateGraph_M
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    (localStateGraph G T D).M = (localArcList G T D).length := rfl

noncomputable def radialWalkToStateGraph
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ∀ {x y : StateVertex (localRadialParams G T D)}
      (w : (localRadialParams G T D).StateWalk x y),
      { q : (localStateGraph G T D).Walk (localStateEquiv G T D x) (localStateEquiv G T D y) //
        q.len = w.len ∧
        ∀ (leW : ℝ → Prop), (∀ a, a ≤ w.maxArcLen → leW a) →
          StateWalkAllArcs (fun i => leW ((localStateGraph G T D).len i)) q }
  | _, _, .nil x => ⟨@StateGraph.Walk.nil _ (localStateGraph G T D) (localStateEquiv G T D x), rfl, fun _ _ => trivial⟩
  | x, _, @RadialParams.StateWalk.cons _ _ _ y _ k harc rest => by
    classical
    obtain ⟨q, hqlen, hqall⟩ := radialWalkToStateGraph D rest
    have hmem : (x, y, k) ∈ localArcList G T D := (mem_localArcList_iff G T D x y k).mpr harc
    let idx : Fin (localStateGraph G T D).M :=
      ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
    have heq : (localArcList G T D)[idx.val]'idx.isLt = (x, y, k) :=
      (List.getElem_of_mem hmem).choose_spec.choose_spec
    have hsrc : (localStateGraph G T D).src idx = localStateEquiv G T D x := by
      change localStateEquiv G T D ((localArcList G T D)[idx.val]'idx.isLt).1 = _; rw [heq]
    have hdst : (localStateGraph G T D).dst idx = localStateEquiv G T D y := by
      change localStateEquiv G T D ((localArcList G T D)[idx.val]'idx.isLt).2.1 = _; rw [heq]
    have hlen : (localStateGraph G T D).len idx = (localRadialParams G T D).arcLen k := by
      change (localRadialParams G T D).arcLen ((localArcList G T D)[idx.val]'idx.isLt).2.2 = _; rw [heq]
    refine ⟨StateGraph.Walk.cons idx hsrc hdst q, ?_, ?_⟩
    · simp only [StateGraph.Walk.len, RadialParams.StateWalk.len, hlen, hqlen]
    · intro leW hle
      refine ⟨by dsimp only; rw [hlen]; exact hle _ (le_max_left _ _), ?_⟩
      exact hqall leW fun a ha => hle a (ha.trans (le_max_right _ _))

noncomputable def stateGraphWalkToRadial
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    ∀ {a b : Fin (localStateGraph G T D).N} (q : (localStateGraph G T D).Walk a b),
      { w : (localRadialParams G T D).StateWalk
          ((localStateEquiv G T D).symm a) ((localStateEquiv G T D).symm b) //
        w.len = q.len ∧
        ∀ (leW : ℝ → Prop), leW 0 →
          StateWalkAllArcs (fun i => leW ((localStateGraph G T D).len i)) q →
          leW w.maxArcLen }
  | _, _, .nil a => ⟨RadialParams.StateWalk.nil _, rfl, fun _ h0 _ => h0⟩
  | a, _, @StateGraph.Walk.cons _ _ _ b _ idx hsrc hdst rest => by
    obtain ⟨w, hwlen, hwall⟩ := stateGraphWalkToRadial D rest
    let item := (localArcList G T D)[idx.val]'idx.isLt
    have hmem : item ∈ localArcList G T D := List.getElem_mem idx.isLt
    have harc0 : (localRadialParams G T D).HasArc item.1 item.2.1 item.2.2 :=
      (mem_localArcList_iff G T D _ _ _).mp hmem
    have hsrc' : localStateEquiv G T D item.1 = a := hsrc
    have hdst' : localStateEquiv G T D item.2.1 = b := hdst
    have ha_eq : item.1 = (localStateEquiv G T D).symm a := by
      apply (localStateEquiv G T D).injective
      exact hsrc'.trans ((localStateEquiv G T D).apply_symm_apply a).symm
    have hb_eq : item.2.1 = (localStateEquiv G T D).symm b := by
      apply (localStateEquiv G T D).injective
      exact hdst'.trans ((localStateEquiv G T D).apply_symm_apply b).symm
    have harc : (localRadialParams G T D).HasArc
        ((localStateEquiv G T D).symm a) ((localStateEquiv G T D).symm b) item.2.2 := by
      rwa [← ha_eq, ← hb_eq]
    refine ⟨RadialParams.StateWalk.cons item.2.2 harc w, ?_, ?_⟩
    · simp only [RadialParams.StateWalk.len, StateGraph.Walk.len, hwlen]; rfl
    · intro leW h0 ⟨h1, h2⟩
      have hr := hwall leW h0 h2
      simp only [RadialParams.StateWalk.maxArcLen]
      rcases le_total ((localRadialParams G T D).arcLen item.2.2) w.maxArcLen with h | h
      · rw [max_eq_right h]; exact hr
      · rw [max_eq_left h]; exact h1

/-- Exact equivalence between `StateDirSCC` on `localStateGraph G T D`, `DirThresholdSCC`, and `JoinConnected`. -/
theorem localStateGraph_scc_iff_join (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (x y : StateVertex (localRadialParams G T D)) :
    StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i))
      (localStateEquiv G T D x) (localStateEquiv G T D y) ↔
      JoinConnected G T D leW x y := by
  rw [threshold_join_iff_scc G T hmst D hle0 hdown x y]
  constructor
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    obtain ⟨w1, hlen1, hw1⟩ := stateGraphWalkToRadial G T D q1
    obtain ⟨w2, hlen2, hw2⟩ := stateGraphWalkToRadial G T D q2
    have h1 := hw1 leW hle0 hq1
    have h2 := hw2 leW hle0 hq2
    clear hlen1 hlen2 hw1 hw2
    have hx : (localStateEquiv G T D).symm (localStateEquiv G T D x) = x := Equiv.symm_apply_apply _ x
    have hy : (localStateEquiv G T D).symm (localStateEquiv G T D y) = y := Equiv.symm_apply_apply _ y
    refine ⟨?_, ?_⟩
    · revert w1 h1; rw [hx, hy]; intro w1 h1; exact ⟨w1, h1⟩
    · revert w2 h2; rw [hx, hy]; intro w2 h2; exact ⟨w2, h2⟩
  · rintro ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    obtain ⟨q1, _, hq1⟩ := radialWalkToStateGraph G T D w1
    obtain ⟨q2, _, hq2⟩ := radialWalkToStateGraph G T D w2
    exact ⟨⟨q1, hq1 leW (fun a ha => hdown ha hw1)⟩, ⟨q2, hq2 leW (fun a ha => hdown ha hw2)⟩⟩

theorem localStateGraph_scc_iff_join' (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {leW : ℝ → Prop} (hle0 : leW 0) (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (u v : Fin (localStateGraph G T D).N) :
    StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i)) u v ↔
      JoinConnected G T D leW ((localStateEquiv G T D).symm u) ((localStateEquiv G T D).symm v) := by
  have h := localStateGraph_scc_iff_join G T hmst D hle0 hdown
    ((localStateEquiv G T D).symm u) ((localStateEquiv G T D).symm v)
  have hu : localStateEquiv G T D ((localStateEquiv G T D).symm u) = u := Equiv.apply_symm_apply _ u
  have hv : localStateEquiv G T D ((localStateEquiv G T D).symm v) = v := Equiv.apply_symm_apply _ v
  change StateDirSCC (localStateGraph G T D) (fun i => leW ((localStateGraph G T D).len i))
      (localStateEquiv G T D ((localStateEquiv G T D).symm u))
      (localStateEquiv G T D ((localStateEquiv G T D).symm v)) ↔ _ at h
  rwa [hu, hv] at h

/-! ### 3.2 Block Scale `s_U`, Alignment Cutoff `c = 10`, and Subthreshold Tiny Components `Y` -/

noncomputable def stateBlockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (z : StateVertex (localRadialParams G T D)) : ℝ :=
  if (localRadialParams G T D).stateIsInward z = true then
    (localRadialParams G T D).stateBottom z
  else if (localRadialParams G T D).stateShell z = 0 then
    (localRadialParams G T D).stateBottom z
  else
    (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys z) *
      ((localRadialParams G T D).K : ℝ) ^ ((localRadialParams G T D).stateShell z - 1)

theorem stateBlockScale_nonneg
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (z : StateVertex (localRadialParams G T D)) :
    0 ≤ stateBlockScale G T D z := by
  let P := localRadialParams G T D
  have hanc_nn : 0 ≤ P.compAnchor (P.statePhys z) := by
    by_cases hp : 0 < P.coord (P.statePhys z)
    · exact le_of_lt (P.compAnchor_pos hp)
    · classical simp [RadialParams.compAnchor, hp]
  have hbot_nn : 0 ≤ P.stateBottom z := mul_nonneg hanc_nn (pow_nonneg (Nat.cast_nonneg _) _)
  unfold stateBlockScale
  split_ifs
  · exact hbot_nn
  · exact hbot_nn
  · exact mul_nonneg hanc_nn (pow_nonneg (Nat.cast_nonneg _) _)

theorem block_invariants
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : StateVertex (localRadialParams G T D)}
    (h : (localRadialParams G T D).InSameBlock x y) :
    (localRadialParams G T D).stateIsInward x = (localRadialParams G T D).stateIsInward y ∧
    (localRadialParams G T D).stateShell x = (localRadialParams G T D).stateShell y ∧
    (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys x) =
      (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys y) ∧
    stateBlockScale G T D x = stateBlockScale G T D y := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨e, harc⟩ := hstep
    have hanc := (localRadialParams G T D).compAnchor_eq_of_nearEdge harc.1 harc.2.1
    have hph : (localRadialParams G T D).stateIsInward b = (localRadialParams G T D).stateIsInward c ∧
        (localRadialParams G T D).stateShell b = (localRadialParams G T D).stateShell c := by
      rcases harc.2.2 with ⟨hb, hc, hs⟩ | ⟨hb, hc, hs⟩
      · exact ⟨hb.trans hc.symm, hs⟩
      · have hbi : (localRadialParams G T D).stateIsInward b = false := by
          cases hk : b.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hb ⊢
        have hci : (localRadialParams G T D).stateIsInward c = false := by
          cases hk : c.1.2 <;> simp [stateIsInward, stateIsOutward, CopyKind.isInward, CopyKind.isOutward, hk] at hc ⊢
        exact ⟨hbi.trans hci.symm, hs⟩
    have hbot : (localRadialParams G T D).stateBottom b = (localRadialParams G T D).stateBottom c := by
      unfold RadialParams.stateBottom
      change (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys b) * _ =
        (localRadialParams G T D).compAnchor ((localRadialParams G T D).statePhys c) * _
      rw [hanc, hph.2]
    refine ⟨ih.1.trans hph.1, ih.2.1.trans hph.2, ih.2.2.1.trans hanc, ?_⟩
    rw [ih.2.2.2]
    unfold stateBlockScale
    rw [hph.1, hph.2, hbot, hanc]

theorem block_statePhys_inj
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {x y : StateVertex (localRadialParams G T D)}
    (h : (localRadialParams G T D).InSameBlock x y)
    (hp : (localRadialParams G T D).statePhys x = (localRadialParams G T D).statePhys y) :
    x = y := by
  obtain ⟨hin, hsh, _, _⟩ := block_invariants G T D h
  apply Subtype.ext; apply Prod.ext; exact hp
  rcases x with ⟨⟨vx, kx⟩, hvx⟩
  rcases y with ⟨⟨vy, ky⟩, hvy⟩
  change vx = vy at hp; subst hp
  simp only [stateIsInward, stateShell, CopyKind.isInward] at hin hsh
  cases kx <;> cases ky <;> simp_all
  · have h1 : 1 ≤ (localRadialParams G T D).nativeShell vx := by
      classical simp [isValidCopy] at hvy; exact hvy.2
    omega
  · have h1 : 1 ≤ (localRadialParams G T D).nativeShell vx := by
      classical simp [isValidCopy] at hvx; exact hvx.2
    omega

theorem blockSize_le_n
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) :
    blockSize (localRadialParams G T D) B ≤ G.n := by
  let P := localRadialParams G T D
  have hinj : Function.Injective (fun u : { z : StateVertex P // P.blockOf z = B } => P.statePhys u.1) := by
    intro a b hab
    apply Subtype.ext
    exact block_statePhys_inj G T D ((P.blockOf_eq_iff a.1 b.1).mp (a.2.trans b.2.symm)) hab
  calc blockSize P B
      = Fintype.card { z : StateVertex P // P.blockOf z = B } := by
        unfold blockSize blockStates; rw [Fintype.card_subtype]
    _ ≤ Fintype.card (Fin (reducedGraph G T).n) := Fintype.card_le_of_injective _ hinj
    _ = G.n := by rw [Fintype.card_fin]; rfl

theorem nonsingleton_block_pos
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B) :
    0 < D.r ((localRadialParams G T D).statePhys z) := by
  let P := localRadialParams G T D
  have hcard2 : 2 ≤ (blockStates P B).card := hns
  have hz_mem : z ∈ blockStates P B := by
    classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
  obtain ⟨w, hw_mem, hwz⟩ : ∃ w ∈ blockStates P B, w ≠ z := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (blockStates P B).card)
    by_cases haz : a = z
    · exact ⟨b, hb, fun h => hab (haz.trans h.symm)⟩
    · exact ⟨a, ha, haz⟩
  have hw_blk : P.blockOf w = B := by classical exact (Finset.mem_filter.mp hw_mem).2
  have hsame : P.InSameBlock w z := (P.blockOf_eq_iff w z).mp (hw_blk.trans hz.symm)
  cases hsame with
  | refl => exact absurd rfl hwz
  | tail _ hstep =>
    obtain ⟨e, harc⟩ := hstep
    have hne := (P.isNearRadial_iff e).mp harc.1
    rcases harc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hne.2.2.1
    · exact h1 ▸ hne.2.1

noncomputable def blockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) : ℝ :=
  stateBlockScale G T D (blockStates_nonempty (localRadialParams G T D) B).choose

theorem blockScale_nonneg
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks) :
    0 ≤ blockScale G T D B :=
  stateBlockScale_nonneg G T D _

theorem blockScale_eq_stateBlockScale
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (B : Fin (localRadialParams G T D).numBlocks)
    {z : StateVertex (localRadialParams G T D)} (hz : (localRadialParams G T D).blockOf z = B) :
    blockScale G T D B = stateBlockScale G T D z := by
  let P := localRadialParams G T D
  let z0 := (blockStates_nonempty P B).choose
  have hz0 : P.blockOf z0 = B := by
    classical exact (Finset.mem_filter.mp (blockStates_nonempty P B).choose_spec).2
  exact (block_invariants G T D ((P.blockOf_eq_iff z0 z).mp (hz0.trans hz.symm))).2.2.2

theorem stateBlockScale_bounds
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {z : StateVertex (localRadialParams G T D)}
    (hpos : 0 < D.r ((localRadialParams G T D).statePhys z)) :
    0 < stateBlockScale G T D z ∧
    stateBlockScale G T D z ≤ D.r ((localRadialParams G T D).statePhys z) ∧
    D.r ((localRadialParams G T D).statePhys z) <
      ((localRadialParams G T D).K : ℝ) ^ 2 * stateBlockScale G T D z := by
  let P := localRadialParams G T D
  have ha_pos : 0 < P.compAnchor (P.statePhys z) := P.compAnchor_pos hpos
  have hK_pos : 0 < (P.K : ℝ) := P.K_real_pos
  have hK2 : (2 : ℝ) ≤ (P.K : ℝ) := P.K_real_ge_two
  unfold stateBlockScale
  by_cases hin : (localRadialParams G T D).stateIsInward z = true
  · rw [if_pos hin]
    have ⟨hlo, hhi⟩ := P.inward_state_bounds hpos hin
    exact ⟨P.stateBottom_pos hpos, hlo, hhi⟩
  · rw [if_neg hin]
    have ⟨hlo, hhi⟩ := P.nativeShell_spec hpos
    by_cases hsh0 : (localRadialParams G T D).stateShell z = 0
    · rw [if_pos hsh0]
      have hk_out : z.1.2 = .outNative := by
        cases hk : z.1.2 with
        | inNative => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | inLower => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | outNative => rfl
        | outUpper => simp [stateShell, hk] at hsh0
      have hns0 : P.nativeShell (P.statePhys z) = 0 := by
        simpa [stateShell, statePhys, hk_out] using hsh0
      have hbot_eq : P.stateBottom z = P.compAnchor (P.statePhys z) := by
        unfold RadialParams.stateBottom
        change P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z) = P.compAnchor (P.statePhys z)
        rw [hsh0, pow_zero, mul_one]
      change 0 < P.stateBottom z ∧ P.stateBottom z ≤ P.coord (P.statePhys z) ∧
        P.coord (P.statePhys z) < (P.K : ℝ) ^ 2 * P.stateBottom z
      rw [hbot_eq]
      rw [hns0] at hlo hhi
      simp only [pow_zero, mul_one, zero_add, pow_one] at hlo hhi
      refine ⟨ha_pos, hlo, lt_of_lt_of_le hhi ?_⟩
      have hKK : (P.K : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith
      nlinarith
    · rw [if_neg hsh0]
      have hpos_s : 0 < P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z - 1) :=
        mul_pos ha_pos (pow_pos hK_pos _)
      have hsh_cases : P.stateShell z = P.nativeShell (P.statePhys z) ∨
          P.stateShell z = P.nativeShell (P.statePhys z) + 1 := by
        cases hk : z.1.2 with
        | inNative => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | inLower => simp [stateIsInward, CopyKind.isInward, hk] at hin
        | outNative => left; simp [stateShell, statePhys, hk]
        | outUpper => right; simp [stateShell, statePhys, hk]
      refine ⟨hpos_s, ?_, ?_⟩
      · have hpow_le : (P.K : ℝ) ^ (P.stateShell z - 1) ≤ (P.K : ℝ) ^ (P.nativeShell (P.statePhys z)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact (mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha_pos)).trans hlo
      · have hpow_le : (P.K : ℝ) ^ (P.nativeShell (P.statePhys z) + 1) ≤
            (P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.stateShell z - 1) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) (by omega)
        have h1 : P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.nativeShell (P.statePhys z) + 1) ≤
            (P.K : ℝ) ^ 2 * (P.compAnchor (P.statePhys z) * (P.K : ℝ) ^ (P.stateShell z - 1)) := by
          calc _ ≤ P.compAnchor (P.statePhys z) * ((P.K : ℝ) ^ 2 * (P.K : ℝ) ^ (P.stateShell z - 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (le_of_lt ha_pos)
            _ = _ := by ring
        exact lt_of_lt_of_le hhi h1

theorem block_intrastate_edge_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    {x y : StateVertex (localRadialParams G T D)} {e : Fin (reducedGraph G T).m}
    (hx : (localRadialParams G T D).blockOf x = B)
    (harc : (localRadialParams G T D).HasArc x y (.intrastate e)) :
    (reducedGraph G T).w e ≤
      3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B := by
  let P := localRadialParams G T D
  have hne := (P.isNearRadial_iff e).mp harc.1
  have hrad : localIsMacro G T D e = false := hne.1
  have hy : P.blockOf y = B :=
    ((P.blockOf_eq_iff y x).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm harc⟩)).trans hx
  have hx_pos : 0 < D.r (P.statePhys x) := by
    rcases harc.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hne.2.1
    · exact h2 ▸ hne.2.2.1
  have hy_pos : 0 < D.r (P.statePhys y) := by
    rcases harc.2.1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hne.2.2.1
    · exact h1 ▸ hne.2.1
  have ⟨_, _, hrx⟩ := stateBlockScale_bounds G T D hx_pos
  have ⟨_, _, hry⟩ := stateBlockScale_bounds G T D hy_pos
  rw [← blockScale_eq_stateBlockScale G T D B hx] at hrx
  rw [← blockScale_eq_stateBlockScale G T D B hy] at hry
  have hle := local_radial_edge_le G T hN D harc.2.1 hrad
  have hmax : max (D.r (P.statePhys x)) (D.r (P.statePhys y)) ≤ (P.K : ℝ) ^ 2 * blockScale G T D B :=
    max_le (le_of_lt hrx) (le_of_lt hry)
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Key polynomial bound in the nontrivial range `N > 2 * (L N)^4`:
`3 * h * K^2 ≤ N^5` and `N * (3 * h * K^2) ≤ N^8` (cutoff `c = 10`). -/
theorem local_poly_factor_le (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 ≤ (G.n : ℝ) ^ 5 ∧
    (G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2) ≤ (G.n : ℝ) ^ 8 := by
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hh_le_N : D.h ≤ G.n := by
    change localB G.n + 1 ≤ G.n
    unfold localB; omega
  have hK_lt : (localRadialParams G T D).K < 16 * D.h := (localK_bounds (localB G.n)).2
  have hnat_main : 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ G.n ^ 5 := by
    have hK_le : (localRadialParams G T D).K ≤ 16 * G.n := by omega
    have hK2 : (localRadialParams G T D).K ^ 2 ≤ 256 * G.n ^ 2 := by
      calc (localRadialParams G T D).K ^ 2 ≤ (16 * G.n) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = 256 * G.n ^ 2 := by ring
    have h3 : 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ 768 * G.n ^ 3 := by
      calc 3 * D.h * (localRadialParams G T D).K ^ 2
          ≤ 3 * G.n * (256 * G.n ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hh_le_N) hK2
        _ = 768 * G.n ^ 3 := by ring
    have h768 : 768 ≤ G.n ^ 2 := by
      calc 768 ≤ 32 ^ 2 := by norm_num
        _ ≤ G.n ^ 2 := Nat.pow_le_pow_left hN32 2
    calc 3 * D.h * (localRadialParams G T D).K ^ 2 ≤ 768 * G.n ^ 3 := h3
      _ ≤ G.n ^ 2 * G.n ^ 3 := Nat.mul_le_mul_right _ h768
      _ = G.n ^ 5 := by ring
  have hmain : 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 ≤ (G.n : ℝ) ^ 5 := by
    exact_mod_cast hnat_main
  refine ⟨hmain, ?_⟩
  have hnat8 : G.n * (3 * D.h * (localRadialParams G T D).K ^ 2) ≤ G.n ^ 8 := by
    have hN68 : G.n ^ 6 ≤ G.n ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc G.n * (3 * D.h * (localRadialParams G T D).K ^ 2)
        ≤ G.n * G.n ^ 5 := Nat.mul_le_mul_left _ hnat_main
      _ = G.n ^ 6 := by ring
      _ ≤ G.n ^ 8 := hN68
  exact_mod_cast hnat8

/-- Every edge in `blockMultigraph P B` has strictly positive weight. -/
theorem blockMultigraph_w_pos {G' : PosGraph} (P : RadialParams G')
    (B : Fin P.numBlocks) (e : Fin (blockMultigraph P B).m) :
    0 < (blockMultigraph P B).w e :=
  G'.w_pos ((blockEdgeList P B)[e]).2.2

/-- In an unaligned block (`s_U < σ_U / N^10`), the total weight of all edges in `blockMST B`
is `< σ_U / 2` (so every MST edge has weight `< σ_U / 2`), and every state `z ∈ B` shares the
same `theta z = theta z_U`! -/
theorem unaligned_block_properties (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    {zU : StateVertex (localRadialParams G T D)} (hzU : (localRadialParams G T D).blockOf zU = B)
    (hmin : ∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      theta (localRadialParams G T D) zU ≤ theta (localRadialParams G T D) z)
    {thU σU : ℝ} (hthU : theta (localRadialParams G T D) zU = (thU : WithTop ℝ))
    (hσ_pos : 0 < σU) (hσ_le : σU ≤ thU)
    (hunaligned : blockScale G T D B < σU / (G.n : ℝ) ^ 10) :
    (∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
    (∀ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2) ∧
    (∀ z : StateVertex (localRadialParams G T D), (localRadialParams G T D).blockOf z = B →
      theta (localRadialParams G T D) z = (thU : WithTop ℝ)) := by
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  have ⟨_, hNpoly⟩ := local_poly_factor_le G T hN D
  have hedge_le : ∀ e ∈ (blockMST (localRadialParams G T D) B).edges,
      (blockMultigraph (localRadialParams G T D) B).w e ≤
        3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B := by
    intro e he
    let x := (blockStateEquiv (localRadialParams G T D) B ((blockMultigraph (localRadialParams G T D) B).u e)).1
    let y := (blockStateEquiv (localRadialParams G T D) B ((blockMultigraph (localRadialParams G T D) B).v e)).1
    have hxB : (localRadialParams G T D).blockOf x = B := (blockStateEquiv (localRadialParams G T D) B _).2
    have hbm : IsBlockMSTEdge (localRadialParams G T D) x y ((blockMultigraph (localRadialParams G T D) B).w e) :=
      ⟨B, e, he, rfl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨f, harc, hwf⟩ := hasArc_of_isBlockMSTEdge (localRadialParams G T D) hbm
    rw [← hwf]
    exact block_intrastate_edge_le G T hN D hxB harc
  have hcard_le : ((blockMST (localRadialParams G T D) B).edges.card : ℝ) ≤ (G.n : ℝ) := by
    have h1 := (blockMST (localRadialParams G T D) B).card_edges (blockSize_pos (localRadialParams G T D) B)
    have h2 : blockSize (localRadialParams G T D) B ≤ G.n := blockSize_le_n G T D B
    change (blockMST (localRadialParams G T D) B).edges.card + 1 = blockSize (localRadialParams G T D) B at h1
    exact_mod_cast (by omega : (blockMST (localRadialParams G T D) B).edges.card ≤ G.n)
  have hsum_lt : ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2 := by
    have hcoeff_nn : 0 ≤ 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _)
    have hscale_nn : 0 ≤ blockScale G T D B := blockScale_nonneg G T D B
    have hsum1 : ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e ≤
        ((blockMST (localRadialParams G T D) B).edges.card : ℝ) *
          (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) := by
      calc ∑ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e
          ≤ ∑ _e ∈ (blockMST (localRadialParams G T D) B).edges,
              (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) :=
            Finset.sum_le_sum hedge_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ((blockMST (localRadialParams G T D) B).edges.card : ℝ) *
          (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) ≤
        (G.n : ℝ) ^ 8 * blockScale G T D B := by
      calc _ ≤ (G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hcoeff_nn hscale_nn)
        _ = ((G.n : ℝ) * (3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2)) * blockScale G T D B := by ring
        _ ≤ (G.n : ℝ) ^ 8 * blockScale G T D B := mul_le_mul_of_nonneg_right hNpoly hscale_nn
    have hN8_pos : (0 : ℝ) < (G.n : ℝ) ^ 8 := by positivity
    have hN10_eq : (G.n : ℝ) ^ 8 * (σU / (G.n : ℝ) ^ 10) = σU / (G.n : ℝ) ^ 2 := by
      have hNne : (G.n : ℝ) ≠ 0 := by linarith
      field_simp
    have hN2_gt : (2 : ℝ) < (G.n : ℝ) ^ 2 := by nlinarith
    have hdiv_lt : σU / (G.n : ℝ) ^ 2 < σU / 2 :=
      div_lt_div_of_pos_left hσ_pos (by norm_num) hN2_gt
    have hstrict : (G.n : ℝ) ^ 8 * blockScale G T D B < σU / (G.n : ℝ) ^ 2 := by
      rw [← hN10_eq]; exact mul_lt_mul_of_pos_left hunaligned hN8_pos
    linarith
  have heach_lt : ∀ e ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w e < σU / 2 := by
    intro e he
    have hle : (blockMultigraph (localRadialParams G T D) B).w e ≤
        ∑ f ∈ (blockMST (localRadialParams G T D) B).edges, (blockMultigraph (localRadialParams G T D) B).w f :=
      Finset.single_le_sum (fun f _ => (blockMultigraph (localRadialParams G T D) B).w_nonneg f) he
    linarith
  refine ⟨hsum_lt, heach_lt, fun z hz => ?_⟩
  have hge := hmin z hz
  rw [hthU] at hge
  have hlift_mst : ∀ (i j : Fin (blockMultigraph (localRadialParams G T D) B).n),
      ∃ q : (localRadialParams G T D).StateWalk
          (blockStateEquiv (localRadialParams G T D) B i).1 (blockStateEquiv (localRadialParams G T D) B j).1,
        q.isMacroFree ∧ q.maxArcLen ≤ thU := by
    intro i j
    have hwalk : ∀ {a b : Fin (blockMultigraph (localRadialParams G T D) B).n}
        (w : (blockMultigraph (localRadialParams G T D) B).Walk a b),
        WalkUsesOnly (blockMST (localRadialParams G T D) B).edges w →
        ∃ q : (localRadialParams G T D).StateWalk
            (blockStateEquiv (localRadialParams G T D) B a).1 (blockStateEquiv (localRadialParams G T D) B b).1,
          q.isMacroFree ∧ q.maxArcLen ≤ thU := by
      intro a b w hw
      induction w with
      | nil a => exact ⟨.nil _, trivial, by change (0 : ℝ) ≤ thU; linarith⟩
      | @cons a' b' _ e hstep rest ih =>
        obtain ⟨qrest, hqmf, hqmax⟩ := ih hw.2
        have hbm : IsBlockMSTEdge (localRadialParams G T D)
            (blockStateEquiv (localRadialParams G T D) B a').1
            (blockStateEquiv (localRadialParams G T D) B b').1
            ((blockMultigraph (localRadialParams G T D) B).w e) := by
          refine ⟨B, e, hw.1, rfl, ?_⟩
          rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        obtain ⟨f, harc, hwf⟩ := hasArc_of_isBlockMSTEdge (localRadialParams G T D) hbm
        refine ⟨.cons (.intrastate f) harc qrest, ⟨rfl, hqmf⟩, ?_⟩
        simp only [RadialParams.StateWalk.maxArcLen, RadialParams.arcLen, hwf]
        exact max_le (by linarith [heach_lt e hw.1]) hqmax
    exact hwalk (treePath (blockMST (localRadialParams G T D) B) i j)
      (treePath_usesOnly (blockMST (localRadialParams G T D) B) i j)
  let izU := (blockStateEquiv (localRadialParams G T D) B).symm ⟨zU, hzU⟩
  let iz := (blockStateEquiv (localRadialParams G T D) B).symm ⟨z, hz⟩
  have heqU : (blockStateEquiv (localRadialParams G T D) B izU).1 = zU := by
    change (blockStateEquiv (localRadialParams G T D) B
      ((blockStateEquiv (localRadialParams G T D) B).symm ⟨zU, hzU⟩)).1 = zU
    rw [Equiv.apply_symm_apply]
  have heqz : (blockStateEquiv (localRadialParams G T D) B iz).1 = z := by
    change (blockStateEquiv (localRadialParams G T D) B
      ((blockStateEquiv (localRadialParams G T D) B).symm ⟨z, hz⟩)).1 = z
    rw [Equiv.apply_symm_apply]
  have hcast_walk : ∀ {a b a' b' : StateVertex (localRadialParams G T D)}, a = a' → b = b' →
      (∃ q : (localRadialParams G T D).StateWalk a b, q.isMacroFree ∧ q.maxArcLen ≤ thU) →
      ∃ q : (localRadialParams G T D).StateWalk a' b', q.isMacroFree ∧ q.maxArcLen ≤ thU := by
    rintro _ _ _ _ rfl rfl h; exact h
  obtain ⟨q_to, hmf_to, hmax_to⟩ := hcast_walk heqU heqz (hlift_mst izU iz)
  obtain ⟨q_from, hmf_from, hmax_from⟩ := hcast_walk heqz heqU (hlift_mst iz izU)
  have hI_le : I_star (localRadialParams G T D) zU ≤ (thU : WithTop ℝ) := hthU ▸ le_max_left _ _
  have hO_le : O_star (localRadialParams G T D) zU ≤ (thU : WithTop ℝ) := hthU ▸ le_max_right _ _
  obtain ⟨di, hdi⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hI_le (WithTop.coe_lt_top _)))
  obtain ⟨do_, hdo⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt hO_le (WithTop.coe_lt_top _)))
  obtain ⟨e_in, h_in, q_in, hm_in, hmf_in, hmax_in⟩ := I_star_attained (localRadialParams G T D) hdi.symm
  obtain ⟨e_out, y_out, q_out, hm_out, hmf_out, hmax_out⟩ := O_star_attained (localRadialParams G T D) hdo.symm
  have hdi_le : di ≤ thU := WithTop.coe_le_coe.mp (hdi ▸ hI_le)
  have hdo_le : do_ ≤ thU := WithTop.coe_le_coe.mp (hdo ▸ hO_le)
  have hIz : I_star (localRadialParams G T D) z ≤ (thU : WithTop ℝ) := by
    refine (I_star_le_of_walk (localRadialParams G T D) hm_in (q_in.append q_to)
      ((RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hmf_in, hmf_to⟩)).trans ?_
    apply WithTop.coe_le_coe.mpr
    rw [RadialParams.StateWalk.maxArcLen_append]
    exact max_le (le_trans (le_max_left _ _) (hmax_in.trans_le hdi_le))
      (max_le (le_trans (le_max_right _ _) (hmax_in.trans_le hdi_le)) hmax_to)
  have hOz : O_star (localRadialParams G T D) z ≤ (thU : WithTop ℝ) := by
    refine (O_star_le_of_walk (localRadialParams G T D) hm_out (q_from.append q_out)
      ((RadialParams.StateWalk.isMacroFree_append _ _).mpr ⟨hmf_from, hmf_out⟩)).trans ?_
    apply WithTop.coe_le_coe.mpr
    rw [RadialParams.StateWalk.maxArcLen_append]
    exact max_le (le_trans (le_max_left _ _) (hmax_out.trans_le hdo_le))
      (max_le hmax_from (le_trans (le_max_right _ _) (hmax_out.trans_le hdo_le)))
  exact le_antisymm (max_le hIz hOz) hge

/-- In an aligned block (`s_U ≥ σ_U / N^10`), `s_U ≤ θ(z_U) ≤ N^8 * σ_U` and every intrastate
block edge has weight `≤ 3 * h * K^2 * s_U ≤ N^13 * σ_U < N^16 * σ_U`! -/
theorem aligned_block_bounds (hmst : T.IsMST) (hN : 2 * (L G.n) ^ 4 < G.n)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {zU : StateVertex (localRadialParams G T D)} (hzU : (localRadialParams G T D).blockOf zU = B)
    {thU σU : ℝ} (hthU : theta (localRadialParams G T D) zU = (thU : WithTop ℝ))
    (hσ_pos : 0 < σU)
    (hθ_le : thU ≤ 3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * (G.n : ℝ) ^ 3 * σU) :
    blockScale G T D B ≤ thU ∧
    thU ≤ (G.n : ℝ) ^ 8 * σU ∧
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B ≤ (G.n : ℝ) ^ 13 * σU ∧
    3 * (D.h : ℝ) * ((localRadialParams G T D).K : ℝ) ^ 2 * blockScale G T D B < (G.n : ℝ) ^ 16 * σU := by
  let P := localRadialParams G T D
  have hN32 : 32 ≤ G.n := nontrivial_L4_ge_32 G.n hN
  have hN32R : (32 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hN32
  have ⟨hpoly, _⟩ := local_poly_factor_le G T hN D
  have hzU_pos : 0 < D.r (P.statePhys zU) := nonsingleton_block_pos G T D hns hzU
  have ⟨_, hs_le_r, _⟩ := stateBlockScale_bounds G T D hzU_pos
  rw [← blockScale_eq_stateBlockScale G T D B hzU] at hs_le_r
  have hB0_lt : B_0 P zU < ⊤ := (local_supportbase G T hmst hN D zU).1.mpr (by rw [hthU]; exact WithTop.coe_lt_top _)
  obtain ⟨b0, hb0⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hB0_lt)
  have hr_le_th : D.r (P.statePhys zU) ≤ thU :=
    ((local_supportbase G T hmst hN D zU).2 b0 thU hb0.symm hthU).1
  have hs_le_th : blockScale G T D B ≤ thU := hs_le_r.trans hr_le_th
  have hth_le8 : thU ≤ (G.n : ℝ) ^ 8 * σU := by
    calc thU ≤ (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * ((G.n : ℝ) ^ 3 * σU) := by linarith
      _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 3 * σU) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (G.n : ℝ) ^ 8 * σU := by ring
  have h13 : 3 * (D.h : ℝ) * (P.K : ℝ) ^ 2 * blockScale G T D B ≤ (G.n : ℝ) ^ 13 * σU := by
    have hs_nn : 0 ≤ blockScale G T D B := blockScale_nonneg G T D B
    calc (3 * (D.h : ℝ) * (P.K : ℝ) ^ 2) * blockScale G T D B
        ≤ (G.n : ℝ) ^ 5 * blockScale G T D B := mul_le_mul_of_nonneg_right hpoly hs_nn
      _ ≤ (G.n : ℝ) ^ 5 * ((G.n : ℝ) ^ 8 * σU) := mul_le_mul_of_nonneg_left (hs_le_th.trans hth_le8) (by positivity)
      _ = (G.n : ℝ) ^ 13 * σU := by ring
  have h16 : (G.n : ℝ) ^ 13 * σU < (G.n : ℝ) ^ 16 * σU := by
    have hnat : G.n ^ 13 < G.n ^ 16 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have hpow : (G.n : ℝ) ^ 13 < (G.n : ℝ) ^ 16 := by exact_mod_cast hnat
    exact mul_lt_mul_of_pos_right hpow hσ_pos
  exact ⟨hs_le_th, hth_le8, h13, lt_of_le_of_lt h13 h16⟩

/-- **Subthreshold tiny components `Y`** (Section 5.4, lines 307–316). -/
theorem subthreshold_tiny_component_spec (hmst : T.IsMST)
    (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    {B : Fin (localRadialParams G T D).numBlocks}
    (hns : 2 ≤ blockSize (localRadialParams G T D) B)
    {tU : ℝ} (htU : tU ≤ blockScale G T D B)
    (x : StateVertex (localRadialParams G T D)) (hx : (localRadialParams G T D).blockOf x = B) :
    let P := localRadialParams G T D
    let G' := reducedGraph G T
    let T' := reducedSpanningTree G T
    let subStep : StateVertex P → StateVertex P → Prop := fun a b =>
      ∃ e : Fin G'.m, P.HasArc a b (.intrastate e) ∧ G'.w e < tU
    let Y : Finset (StateVertex P) := by
      classical exact Finset.univ.filter fun y => Relation.ReflTransGen subStep x y
    (∀ y ∈ Y, P.blockOf y = B) ∧
    (∀ y ∈ Y, D.owner (P.statePhys y) = D.owner (P.statePhys x)) ∧
    (∀ y ∈ Y, D.r (P.statePhys y) = D.r (P.statePhys x) ∧ blockScale G T D B ≤ D.r (P.statePhys y)) ∧
    (∀ y ∈ Y, P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x)) ∧
    Y.card < localB G.n := by
  classical
  let P := localRadialParams G T D
  let G' := reducedGraph G T
  let T' := reducedSpanningTree G T
  have hmst' : T'.IsMST := reducedSpanningTree_isMST G T hmst
  let subStep : StateVertex P → StateVertex P → Prop := fun a b =>
    ∃ e : Fin G'.m, P.HasArc a b (.intrastate e) ∧ G'.w e < tU
  let Y : Finset (StateVertex P) := Finset.univ.filter fun y => Relation.ReflTransGen subStep x y
  have hx_pos : 0 < D.r (P.statePhys x) := nonsingleton_block_pos G T D hns hx
  have hx_notA : P.statePhys x ∉ D.A := (D.r_pos_iff _).mp hx_pos
  have ⟨_, hs_le_rx, _⟩ := stateBlockScale_bounds G T D hx_pos
  rw [← blockScale_eq_stateBlockScale G T D B hx] at hs_le_rx
  have hstep_prop : ∀ a b : StateVertex P, P.blockOf a = B → subStep a b →
      P.blockOf b = B ∧
      D.owner (P.statePhys b) = D.owner (P.statePhys a) ∧
      D.r (P.statePhys b) = D.r (P.statePhys a) ∧
      (∀ w ∈ (treePath T' (P.statePhys a) (P.statePhys b)).support, w ∉ D.A) := by
    intro a b ha ⟨e, harc, hlt⟩
    have hb : P.blockOf b = B :=
      ((P.blockOf_eq_iff b a).mpr (Relation.ReflTransGen.single ⟨e, P.hasArc_intrastate_symm harc⟩)).trans ha
    have ha_pos : 0 < D.r (P.statePhys a) := nonsingleton_block_pos G T D hns ha
    have ⟨_, hs_le_ra, _⟩ := stateBlockScale_bounds G T D ha_pos
    rw [← blockScale_eq_stateBlockScale G T D B ha] at hs_le_ra
    have hw_lt_ra : G'.w e < D.r (P.statePhys a) := lt_of_lt_of_le hlt (htU.trans hs_le_ra)
    have hown : D.owner (P.statePhys b) = D.owner (P.statePhys a) := by
      by_contra hne
      have := (D.intercell_bounds hmst' harc.2.1 (Ne.symm hne)).1
      linarith
    have hr : D.r (P.statePhys b) = D.r (P.statePhys a) := by
      by_contra hne
      have := (D.diff_r_bounds hmst' harc.2.1 (Ne.symm hne)).1
      linarith
    have hnoA : ∀ w ∈ (treePath T' (P.statePhys a) (P.statePhys b)).support, w ∉ D.A := by
      intro w hw hwA
      have h1 : b_T T' (P.statePhys a) w ≤ b_T T' (P.statePhys a) (P.statePhys b) :=
        (b_T_le_of_mem_treePath T' hw).1
      have h2 : b_T T' (P.statePhys a) (P.statePhys b) ≤ G'.w e :=
        mst_bottleneck_le_edge hmst' harc.2.1
      have h3 : D.r (P.statePhys a) ≤ b_T T' (P.statePhys a) w := D.anypivot _ hwA
      linarith
    exact ⟨hb, hown, hr, hnoA⟩
  have hind : ∀ y : StateVertex P, Relation.ReflTransGen subStep x y →
      P.blockOf y = B ∧
      D.owner (P.statePhys y) = D.owner (P.statePhys x) ∧
      D.r (P.statePhys y) = D.r (P.statePhys x) ∧
      P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x) := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨hx, rfl, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩⟩
      rw [treePath_self] at hw
      simp only [Multigraph.Walk.support, List.mem_singleton] at hw
      rw [hw]; exact hx_notA
    | @tail b c _ hstep ih =>
      obtain ⟨hb, hown_b, hr_b, hcomp_b⟩ := ih
      obtain ⟨hc, hown_bc, hr_bc, hnoA_bc⟩ := hstep_prop b c hb hstep
      refine ⟨hc, hown_bc.trans hown_b, hr_bc.trans hr_b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩⟩
      rcases treePath_mem_support_of_append T' (P.statePhys x) (P.statePhys b) (P.statePhys c) w hw with h1 | h2
      · exact (Finset.mem_filter.mp hcomp_b).2 w h1
      · exact hnoA_bc w h2
  have hY_blk : ∀ y ∈ Y, P.blockOf y = B := fun y hy => (hind y (Finset.mem_filter.mp hy).2).1
  have hY_own : ∀ y ∈ Y, D.owner (P.statePhys y) = D.owner (P.statePhys x) :=
    fun y hy => (hind y (Finset.mem_filter.mp hy).2).2.1
  have hY_r : ∀ y ∈ Y, D.r (P.statePhys y) = D.r (P.statePhys x) ∧ blockScale G T D B ≤ D.r (P.statePhys y) :=
    fun y hy => by
      have hr := (hind y (Finset.mem_filter.mp hy).2).2.2.1
      exact ⟨hr, hr ▸ hs_le_rx⟩
  have hY_comp : ∀ y ∈ Y, P.statePhys y ∈ pivotDeletedComp G' T' D.A (P.statePhys x) :=
    fun y hy => (hind y (Finset.mem_filter.mp hy).2).2.2.2
  have hY_card : Y.card < localB G.n := by
    have hinj : Set.InjOn P.statePhys (Y : Set (StateVertex P)) := by
      intro a ha b hb hab
      have hba := hY_blk a ha
      have hbb := hY_blk b hb
      exact block_statePhys_inj G T D ((P.blockOf_eq_iff a b).mp (hba.trans hbb.symm)) hab
    have hsub : Y.image P.statePhys ⊆ pivotDeletedComp G' T' D.A (P.statePhys x) := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact hY_comp y hy
    calc Y.card = (Y.image P.statePhys).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (pivotDeletedComp G' T' D.A (P.statePhys x)).card := Finset.card_le_card hsub
      _ < localB G.n := D.comp_card_lt (P.statePhys x) hx_notA
  exact ⟨hY_blk, hY_own, hY_r, hY_comp, hY_card⟩

end GeneralBranch

end SSSP.Local
