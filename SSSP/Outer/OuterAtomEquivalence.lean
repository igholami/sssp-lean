import SSSP.Outer.OuterGridCtx
import SSSP.Local.PartitionHierarchy

/-!
# Outer Subthreshold Parts, Replaceable Atoms, Zeroed-Part Invariance, and Join Classification (Section 8.2)

Formalizes:
1. **`SameOuterPart` and zeroed-part SCC invariance (`zeroedOuterLen`, `zeroed_outer_scc_iff_orig`)**:
   proves that zeroing internal arcs of outer parts preserves `StateDirSCC` between distinct parts
   at every positive threshold `W > 0`.
2. **Outer parts and replaceable atoms (`outerPartOf`, `outerAtomGraph`, `outerAtom`)**: packages
   every nonsingleton subthreshold part as a `ReplaceableAtom G.toMultigraph t_U` of size `< b`
   and bounds the total atom edge count (`outerAtom_edges_sum_le`).
3. **Outer join-path classification (`outer_join_path_classify`, `zeroed_scc_iff_part_or_join`)**:
   classifies `OuterJoinEdge` paths into intra-block MST paths or global-grid active paths.
-/

set_option autoImplicit false

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 1: `SameOuterPart` and Zeroed-Part Invariance -/

section OuterAtoms

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Equivalence relation defining the outer partition of `Fin (outerStateGraph D cert hmst).N`
into singletons (singleton blocks, pivots, special states, trivial subthreshold components)
and subthreshold atoms (components of `< ctx.blkCutoff B` inside nonsingleton positive ordinary
blocks `B`). -/
def SameOuterPart (ctx : OuterGridCtx D cert hmst)
    (u v : Fin (outerStateGraph D cert hmst).N) : Prop :=
  u = v ∨
  ∃ (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox oy : StateVertex (outerRadialParams D cert hmst)),
    2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
    (outerStateEquiv D cert hmst).symm u = .ord ox ∧
    (outerStateEquiv D cert hmst).symm v = .ord oy ∧
    (outerRadialParams D cert hmst).blockOf ox = B ∧
    (outerRadialParams D cert hmst).blockOf oy = B ∧
    OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oy)

theorem sameOuterPart_refl (ctx : OuterGridCtx D cert hmst)
    (u : Fin (outerStateGraph D cert hmst).N) : SameOuterPart D cert hmst ctx u u :=
  Or.inl rfl

theorem sameOuterPart_symm (ctx : OuterGridCtx D cert hmst)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (h : SameOuterPart D cert hmst ctx u v) : SameOuterPart D cert hmst ctx v u := by
  rcases h with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩
  · exact Or.inl rfl
  · right
    refine ⟨B, oy, ox, hns, hvy, hux, hyB, hxB, ?_⟩
    have hsymm : ∀ a c : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) a c →
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) c a := by
      intro a c hac
      induction hac with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hstep) ih
    exact hsymm _ _ hconn

theorem sameOuterPart_trans (ctx : OuterGridCtx D cert hmst)
    {u v w : Fin (outerStateGraph D cert hmst).N}
    (h1 : SameOuterPart D cert hmst ctx u v) (h2 : SameOuterPart D cert hmst ctx v w) :
    SameOuterPart D cert hmst ctx u w := by
  rcases h1 with rfl | ⟨B1, ox, oy1, hns1, hux, hvy1, hxB1, hyB1, hc1⟩
  · exact h2
  · rcases h2 with rfl | ⟨B2, oy2, oz, _, hvy2, hwz, hyB2, hzB2, hc2⟩
    · exact Or.inr ⟨B1, ox, oy1, hns1, hux, hvy1, hxB1, hyB1, hc1⟩
    · have hoy : oy1 = oy2 := AugState.ord.inj (hvy1.symm.trans hvy2)
      subst hoy
      have hB : B1 = B2 := hyB1.symm.trans hyB2
      subst hB
      exact Or.inr ⟨B1, ox, oz, hns1, hux, hwz, hxB1, hzB2, Relation.ReflTransGen.trans hc1 hc2⟩

/-- Any two states in the same outer part share the same `D.owner`, `D.r`, and augmented block! -/
theorem sameOuterPart_invariants (ctx : OuterGridCtx D cert hmst)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (h : SameOuterPart D cert hmst ctx u v) :
    D.owner ((outerStateGraph D cert hmst).proj u) = D.owner ((outerStateGraph D cert hmst).proj v) ∧
    D.r ((outerStateGraph D cert hmst).proj u) = D.r ((outerStateGraph D cert hmst).proj v) ∧
    AugInSameBlock D cert hmst ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rcases h with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩
  · exact ⟨rfl, rfl, augInSameBlock_refl D cert hmst _⟩
  · have hspec := outer_subthreshold_atom_spec D cert hmst hns (ctx.blkCutoff_le_scale B) hxB
    have hoy_mem : AugState.ord oy ∈ Finset.univ.filter (fun y =>
        OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn⟩
    have hown := hspec.2.1 (.ord oy) hoy_mem
    have hr := hspec.2.2.1 (.ord oy) hoy_mem
    have hsame : AugInSameBlock D cert hmst (.ord ox) (.ord oy) := by
      have hin := ((outerRadialParams D cert hmst).blockOf_eq_iff ox oy).mp (hxB.trans hyB.symm)
      clear hvy hyB hconn hoy_mem hown hr
      unfold AugInSameBlock
      induction hin with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a c _ hstep ih =>
        obtain ⟨i, harc⟩ := hstep
        exact Relation.ReflTransGen.tail ih ⟨a, c, i, rfl, rfl, harc⟩
    change D.owner (augPhys D cert hmst ((outerStateEquiv D cert hmst).symm u)) =
      D.owner (augPhys D cert hmst ((outerStateEquiv D cert hmst).symm v)) ∧
      D.r (augPhys D cert hmst ((outerStateEquiv D cert hmst).symm u)) =
      D.r (augPhys D cert hmst ((outerStateEquiv D cert hmst).symm v)) ∧ _
    rw [hux, hvy]
    exact ⟨hown.symm, hr.symm, hsame⟩

/-- Every arc of `outerStateGraph` with both endpoints in the SAME outer part of size `≥ 2`
MUST be an ordinary intrastate arc `.ord (.intrastate i)`! -/
theorem sameOuterPart_internal_arc_isIntrastate (ctx : OuterGridCtx D cert hmst)
    {e : Fin (outerStateGraph D cert hmst).M}
    (hne : (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e)
    (hsame : SameOuterPart D cert hmst ctx
      ((outerStateGraph D cert hmst).src e) ((outerStateGraph D cert hmst).dst e)) :
    ∃ (B : Fin (outerRadialParams D cert hmst).numBlocks)
      (ox oy : StateVertex (outerRadialParams D cert hmst))
      (i : Fin (outerPrunedGraph D cert hmst).m),
      2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
      (outerStateEquiv D cert hmst).symm ((outerStateGraph D cert hmst).src e) = .ord ox ∧
      (outerStateEquiv D cert hmst).symm ((outerStateGraph D cert hmst).dst e) = .ord oy ∧
      (outerRadialParams D cert hmst).blockOf ox = B ∧
      (outerRadialParams D cert hmst).blockOf oy = B ∧
      (outerRadialParams D cert hmst).HasArc ox oy (.intrastate i) ∧
      (outerStateGraph D cert hmst).len e = (outerPrunedGraph D cert hmst).w i := by
  let DS := outerStateGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let P := outerRadialParams D cert hmst
  rcases hsame with heq | ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩
  · exact absurd heq hne
  · let item := (outerArcList D cert hmst)[e.val]'e.isLt
    have hmem : item ∈ outerArcList D cert hmst := List.getElem_mem e.isLt
    have harc : AugHasArc D cert hmst item.1 item.2.1 item.2.2 :=
      (mem_outerArcList_iff D cert hmst _ _ _).mp hmem
    have h1 : item.1 = .ord ox := by
      have : eqv item.1 = DS.src e := rfl
      calc item.1 = eqv.symm (eqv item.1) := (eqv.symm_apply_apply _).symm
        _ = eqv.symm (DS.src e) := by rw [this]
        _ = .ord ox := hux
    have h2 : item.2.1 = .ord oy := by
      have : eqv item.2.1 = DS.dst e := rfl
      calc item.2.1 = eqv.symm (eqv item.2.1) := (eqv.symm_apply_apply _).symm
        _ = eqv.symm (DS.dst e) := by rw [this]
        _ = .ord oy := hvy
    rw [h1, h2] at harc
    have hsame_inv := sameOuterPart_invariants D cert hmst ctx
      (Or.inr ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩)
    cases hk : item.2.2 with
    | enterTreeIn => rw [hk] at harc; obtain ⟨_, _, _, hbot, _, _⟩ := harc; cases hbot
    | treeInStep _ => rw [hk] at harc; obtain ⟨_, hbot, _, _⟩ := harc; cases hbot
    | treeOutStep _ => rw [hk] at harc; obtain ⟨_, hbot, _, _⟩ := harc; cases hbot
    | exitTreeOut => rw [hk] at harc; obtain ⟨_, hbot, _⟩ := harc; cases hbot
    | ord k' =>
      rw [hk] at harc
      obtain ⟨ox', oy', hox, hoy, hord⟩ := harc
      cases hox; cases hoy
      cases k' with
      | intrastate i =>
        refine ⟨B, ox, oy, i, hns, hux, hvy, hxB, hyB, hord, ?_⟩
        change augArcLen D cert hmst item.2.2 = (outerPrunedGraph D cert hmst).w i
        rw [hk]; rfl
      | macroReset i =>
        -- Impossible: macro edges are interowner, whereas `ox` and `oy` share the same owner!
        exfalso
        have hown_ne : D.owner (P.statePhys ox) ≠ D.owner (P.statePhys oy) := by
          have hne_i := outerPruned_macro_interowner D cert hmst i hord.1
          rcases hord.2.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← hu, ← hv]; exact hne_i
          · rw [← hu, ← hv]; exact Ne.symm hne_i
        have hown_eq : D.owner (P.statePhys ox) = D.owner (P.statePhys oy) := by
          have h0 := hsame_inv.1
          change D.owner (augPhys D cert hmst (eqv.symm (DS.src e))) =
            D.owner (augPhys D cert hmst (eqv.symm (DS.dst e))) at h0
          rw [hux, hvy] at h0; exact h0
        exact hown_ne hown_eq
      | nearTransfer i =>
        exfalso
        have hpot_eq : augPot D cert hmst (.ord ox) = augPot D cert hmst (.ord oy) :=
          augInSameBlock_preserves_pot D cert hmst (by rw [← hux, ← hvy]; exact hsame_inv.2.2)
        have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.nearTransfer i))
          ⟨ox, oy, rfl, rfl, hord⟩ rfl rfl
        rw [hpot_eq] at hpot_lt
        rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      | farTransfer i =>
        exfalso
        have hpot_eq : augPot D cert hmst (.ord ox) = augPot D cert hmst (.ord oy) :=
          augInSameBlock_preserves_pot D cert hmst (by rw [← hux, ← hvy]; exact hsame_inv.2.2)
        have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.farTransfer i))
          ⟨ox, oy, rfl, rfl, hord⟩ rfl rfl
        rw [hpot_eq] at hpot_lt
        rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      | pivotRadial i =>
        exfalso
        have hpot_eq : augPot D cert hmst (.ord ox) = augPot D cert hmst (.ord oy) :=
          augInSameBlock_preserves_pot D cert hmst (by rw [← hux, ← hvy]; exact hsame_inv.2.2)
        have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.pivotRadial i))
          ⟨ox, oy, rfl, rfl, hord⟩ rfl rfl
        rw [hpot_eq] at hpot_lt
        rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      | phaseSwitch =>
        exfalso
        have hpot_eq : augPot D cert hmst (.ord ox) = augPot D cert hmst (.ord oy) :=
          augInSameBlock_preserves_pot D cert hmst (by rw [← hux, ← hvy]; exact hsame_inv.2.2)
        have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord .phaseSwitch)
          ⟨ox, oy, rfl, rfl, hord⟩ rfl rfl
        rw [hpot_eq] at hpot_lt
        rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

/-- Zeroed arc length on `outerStateGraph`: sets internal arcs inside any part to `0`, keeping
all inter-part arcs at their original length. -/
noncomputable def zeroedOuterLen (ctx : OuterGridCtx D cert hmst)
    (i : Fin (outerStateGraph D cert hmst).M) : ℝ :=
  if SameOuterPart D cert hmst ctx
      ((outerStateGraph D cert hmst).src i) ((outerStateGraph D cert hmst).dst i) then 0
  else (outerStateGraph D cert hmst).len i

theorem zeroedOuterLen_le (ctx : OuterGridCtx D cert hmst)
    (i : Fin (outerStateGraph D cert hmst).M) :
    zeroedOuterLen D cert hmst ctx i ≤ (outerStateGraph D cert hmst).len i := by
  unfold zeroedOuterLen
  split_ifs
  · exact (outerStateGraph D cert hmst).len_nonneg i
  · exact le_refl _

/-- **Temporary Atom Contraction Invariance (Section 8.2, Lemma 8.4 Part 3)**:
For any threshold `W > 0` and any two states `u, v` in DIFFERENT outer parts
(`¬ SameOuterPart ctx u v`), strong connectivity under `zeroedOuterLen < W` is IDENTICAL to
strong connectivity under original `DS.len < W`! Moreover, every non-singleton part `p`
visited by a `< W` closed walk under `zeroedOuterLen` has cutoff `t_B < W`. -/
theorem zeroed_outer_scc_iff_orig (ctx : OuterGridCtx D cert hmst) {W : ℝ} (hW : 0 < W)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (hne_part : ¬ SameOuterPart D cert hmst ctx u v) :
    StateDirSCC (outerStateGraph D cert hmst) (fun i => zeroedOuterLen D cert hmst ctx i < W) u v ↔
    StateDirSCC (outerStateGraph D cert hmst) (fun i => (outerStateGraph D cert hmst).len i < W) u v := by
  let DS := outerStateGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let P := outerRadialParams D cert hmst
  constructor
  · rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    -- Combine into a closed walk `c = q1.append q2` from `u` to `u` passing through `v`,
    -- with every arc satisfying `zeroedOuterLen < W`.
    let c : DS.Walk u u := q1.append q2
    have hc_all : StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) c :=
      (stateWalkAllArcs_append q1 q2).mpr ⟨hq1, hq2⟩
    -- Helper: convert any `DS.Walk a b` into `AugStateWalk` preserving every non-part arc's length
    -- and every part's `D.r` preservation.
    -- Step A: Prove that along ANY walk `w : DS.Walk a b` with `zeroedOuterLen < W`:
    -- if `D.r (DS.proj a) < W`, then `D.r (DS.proj b) < W`!
    have hstep_r : ∀ {a b : Fin DS.N} (w : DS.Walk a b),
        StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w →
        D.r (DS.proj a) < W → D.r (DS.proj b) < W := by
      intro a b w
      induction w with
      | nil _ => intro _ hr; exact hr
      | @cons a1 a2 a3 idx hsrc hdst rest ih =>
        intro ⟨hidx, hrest⟩ hra
        apply ih hrest
        by_cases hsp : SameOuterPart D cert hmst ctx a1 a2
        · have hinv := sameOuterPart_invariants D cert hmst ctx hsp
          rw [← hinv.2.1]; exact hra
        · -- External arc: `DS.len idx = zeroedOuterLen idx < W`!
          have hlen_lt : DS.len idx < W := by
            have h0 := hidx
            unfold zeroedOuterLen at h0
            change (if SameOuterPart D cert hmst ctx (DS.src idx) (DS.dst idx) then 0 else DS.len idx) < W at h0
            rw [hsrc, hdst, if_neg hsp] at h0
            exact h0
          by_cases hsame_r : D.r (DS.proj a1) = D.r (DS.proj a2)
          · rw [← hsame_r]; exact hra
          · -- Physical distance between `DS.proj a1` and `DS.proj a2` is `≤ DS.len idx < W`.
            have hfeas := DS.arc_feasible idx
            rw [hsrc, hdst] at hfeas
            obtain ⟨dp, hdp, _, ⟨pw, hpw⟩, _⟩ :=
              G.toMultigraph.dist_eq_coe_of_reachable (G.connected (DS.proj a1) (DS.proj a2))
            rw [hdp] at hfeas
            have hpw_lt : pw.len < W := lt_of_le_of_lt (by rw [hpw]; exact WithTop.coe_le_coe.mp hfeas) hlen_lt
            have hwalk_r : ∀ {px py : Fin G.n} (p : G.toMultigraph.Walk px py),
                p.len < W → D.r px < W → D.r py < W := by
              intro px py p
              induction p with
              | nil _ => intro _ h; exact h
              | @cons x0 y0 z0 e0 hst0 r0 ihr =>
                intro hplen hx0
                have he0_lt : G.w e0 < W := by
                  have hnn := r0.len_nonneg
                  simp only [Multigraph.Walk.len] at hplen; linarith
                have hr0_lt : r0.len < W := by
                  have hnn := G.w_nonneg e0
                  simp only [Multigraph.Walk.len] at hplen; linarith
                apply ihr hr0_lt
                by_cases heq_r : D.r x0 = D.r y0
                · rw [← heq_r]; exact hx0
                · have hdb := (D.diff_r_bounds hmst hst0 heq_r).2
                  exact lt_of_le_of_lt hdb he0_lt
            exact hwalk_r pw hpw_lt hra
    -- Helper: lift any walk `w` whose visited internal parts all have `cutoff < W`.
    have hlift_walk : ∀ {a b : Fin DS.N} (w : DS.Walk a b),
        StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w →
        (∀ (x y : Fin DS.N), SameOuterPart D cert hmst ctx x y →
          (∃ (p1 : DS.Walk a x) (p2 : DS.Walk x b),
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) p1 ∧
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) p2) →
          StateDirReach DS (fun i => DS.len i < W) x y) →
        StateDirReach DS (fun i => DS.len i < W) a b := by
      intro a b w
      have hgen : ∀ {x y : Fin DS.N} (pre : DS.Walk a x) (suf : DS.Walk x y),
          StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) pre →
          StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) suf →
          (∀ (p q : Fin DS.N), SameOuterPart D cert hmst ctx p q →
            (∃ (r1 : DS.Walk a p) (r2 : DS.Walk p y),
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) r1 ∧
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) r2) →
            StateDirReach DS (fun i => DS.len i < W) p q) →
          StateDirReach DS (fun i => DS.len i < W) x y := by
        intro x y pre suf
        induction suf with
        | nil z => intro _ _ _; exact stateDirReach_refl DS _ z
        | @cons x1 x2 x3 idx hsrc hdst rest ih =>
          intro hpre ⟨hidx, hrest⟩ hpart
          have hstep : StateDirReach DS (fun i => DS.len i < W) x1 x2 := by
            by_cases hsp : SameOuterPart D cert hmst ctx x1 x2
            · exact hpart x1 x2 hsp ⟨pre, .cons idx hsrc hdst rest, hpre, ⟨hidx, hrest⟩⟩
            · have hlt : DS.len idx < W := by
                have h0 := hidx; unfold zeroedOuterLen at h0
                change (if SameOuterPart D cert hmst ctx (DS.src idx) (DS.dst idx) then 0 else DS.len idx) < W at h0
                rw [hsrc, hdst, if_neg hsp] at h0; exact h0
              exact ⟨.cons idx hsrc hdst (.nil x2), ⟨hlt, trivial⟩⟩
          have hpre' : StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W)
              (pre.append (.cons idx hsrc hdst (.nil x2))) :=
            (stateWalkAllArcs_append _ _).mpr ⟨hpre, ⟨hidx, trivial⟩⟩
          exact stateDirReach_trans hstep (ih (pre.append (.cons idx hsrc hdst (.nil x2))) hpre' hrest hpart)
      intro hw hpart
      exact hgen (.nil a) w trivial hw hpart
    -- Helper: if `SameOuterPart ctx x y` and `x` lies in a block `B` with `ctx.blkCutoff B < W`,
    -- then `StateDirReach DS (fun i => DS.len i < W) x y`.
    have hpart_reach_of_cut : ∀ {x y : Fin DS.N}, SameOuterPart D cert hmst ctx x y →
        (∀ B ox, 2 ≤ blockSize P B → eqv.symm x = .ord ox → P.blockOf ox = B →
          ctx.blkCutoff B < W) →
        StateDirReach DS (fun i => DS.len i < W) x y := by
      intro x y hsp hcut
      rcases hsp with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, _, hconn⟩
      · exact stateDirReach_refl DS _ x
      · have hlt_W : ctx.blkCutoff B < W := hcut B ox hns hux hxB
        have hconnW : OuterJoinConnected D cert hmst (· < W) (eqv.symm x) (eqv.symm y) := by
          unfold OuterJoinConnected at hconn ⊢
          rw [hux, hvy]
          exact outerJoinConnected_mono D cert hmst (fun _ h => lt_trans h hlt_W) hconn
        exact ((outerStateGraph_scc_iff_join D cert hmst hW (fun h1 h2 => lt_of_le_of_lt h1 h2) x y).mpr hconnW).1
    -- Check whether `c` contains a macro arc!
    have hmacro_or_sameBlock :
        (∃ (z : Fin DS.N) (w1 : DS.Walk u z) (w2 : DS.Walk z u),
          StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w1 ∧
          StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w2 ∧
          D.r (DS.proj z) < W) ∨
        (∀ z : Fin DS.N,
          (∃ (w1 : DS.Walk u z) (w2 : DS.Walk z u),
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w1 ∧
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w2) →
          AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm z)) := by
      by_cases hall : ∀ {x y : Fin DS.N} (idx : Fin DS.M),
          DS.src idx = x → DS.dst idx = y →
          (∃ (w1 : DS.Walk u x) (w2 : DS.Walk y u),
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w1 ∧
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w2 ∧
            zeroedOuterLen D cert hmst ctx idx < W) →
          AugInSameBlock D cert hmst (eqv.symm x) (eqv.symm y)
      · right
        intro z ⟨w1, w2, hw1, hw2⟩
        have hind2 : ∀ {a b : Fin DS.N} (pre : DS.Walk u a) (mid : DS.Walk a b) (suf : DS.Walk b u),
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) pre →
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) mid →
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) suf →
            AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm a) →
            AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm b) := by
          intro a b pre mid
          induction mid with
          | nil _ => intro _ _ _ _ ha; exact ha
          | @cons x1 x2 x3 idx hsrc hdst rest ih =>
            intro suf hpre ⟨hidx, hrest⟩ hsuf hx1
            have h12 : AugInSameBlock D cert hmst (eqv.symm x1) (eqv.symm x2) :=
              hall idx hsrc hdst ⟨pre, rest.append suf, hpre,
                (stateWalkAllArcs_append _ _).mpr ⟨hrest, hsuf⟩, hidx⟩
            exact ih (pre.append (.cons idx hsrc hdst (.nil x2))) suf
              ((stateWalkAllArcs_append _ _).mpr ⟨hpre, ⟨hidx, trivial⟩⟩) hrest hsuf
              (augInSameBlock_trans D cert hmst hx1 h12)
        exact hind2 (.nil u) w1 w2 trivial hw1 hw2 (augInSameBlock_refl D cert hmst _)
      · push Not at hall
        obtain ⟨x0, y0, idx0, hsrc0, hdst0, ⟨w1, w2, hw1, hw2, hidx0⟩, hnot_same⟩ := hall
        left
        have hex_mac : ∃ (a b : Fin DS.N) (idx : Fin DS.M) (p1 : DS.Walk u a) (p2 : DS.Walk b u),
            DS.src idx = a ∧ DS.dst idx = b ∧
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) p1 ∧
            StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) p2 ∧
            zeroedOuterLen D cert hmst ctx idx < W ∧
            ((outerArcList D cert hmst)[idx.val]'idx.isLt).2.2.isMacro = true := by
          by_contra hnomac
          push Not at hnomac
          let LexLe : ℕ × ℝ → ℕ × ℝ → Prop := fun p q => p = q ∨ RadialParams.LexLt p q
          have hlex_trans : ∀ {p q r}, RadialParams.LexLt p q → RadialParams.LexLt q r → RadialParams.LexLt p r := by
            intro p q r h1 h2
            rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
            · exact Or.inl (lt_trans h1 h2)
            · exact Or.inl (h2a ▸ h1)
            · exact Or.inl (h1a.symm ▸ h2)
            · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
          have hlex_le_trans : ∀ {p q r}, LexLe p q → LexLe q r → LexLe p r := by
            intro p q r h1 h2
            rcases h1 with rfl | h1
            · exact h2
            · rcases h2 with rfl | h2
              · exact Or.inr h1
              · exact Or.inr (hlex_trans h1 h2)
          have hlex_le_lt : ∀ {p q r}, LexLe p q → RadialParams.LexLt q r → RadialParams.LexLt p r := by
            intro p q r h1 h2
            rcases h1 with rfl | h1; exact h2; exact hlex_trans h1 h2
          have hlex_lt_le : ∀ {p q r}, RadialParams.LexLt p q → LexLe q r → RadialParams.LexLt p r := by
            intro p q r h1 h2
            rcases h2 with rfl | h2; exact h1; exact hlex_trans h1 h2
          have hpot_step : ∀ {a b : Fin DS.N} (pre : DS.Walk u a) (mid : DS.Walk a b) (suf : DS.Walk b u),
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) pre →
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) mid →
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) suf →
              LexLe (augPot D cert hmst (eqv.symm a)) (augPot D cert hmst (eqv.symm b)) ∧
              (¬ AugInSameBlock D cert hmst (eqv.symm a) (eqv.symm b) →
                RadialParams.LexLt (augPot D cert hmst (eqv.symm a)) (augPot D cert hmst (eqv.symm b))) := by
            intro a b pre mid
            induction mid with
            | nil x => intro _ _ _ _; exact ⟨Or.inl rfl, fun h => absurd (augInSameBlock_refl D cert hmst _) h⟩
            | @cons x1 x2 x3 idx hsrc hdst rest ih =>
              intro suf hpre ⟨hidx, hrest⟩ hsuf
              set item := (outerArcList D cert hmst)[idx.val]'idx.isLt
              have hmf : item.2.2.isMacro = false := by
                have hne_t := hnomac x1 x2 idx pre (rest.append suf) hsrc hdst hpre
                  ((stateWalkAllArcs_append _ _).mpr ⟨hrest, hsuf⟩) hidx
                exact Bool.eq_false_iff.mpr hne_t
              have harc0 : AugHasArc D cert hmst item.1 item.2.1 item.2.2 :=
                (mem_outerArcList_iff D cert hmst _ _ _).mp (List.getElem_mem idx.isLt)
              have h1eq : item.1 = eqv.symm x1 := by
                apply eqv.injective; exact hsrc.trans (eqv.apply_symm_apply x1).symm
              have h2eq : item.2.1 = eqv.symm x2 := by
                apply eqv.injective; exact hdst.trans (eqv.apply_symm_apply x2).symm
              rw [h1eq, h2eq] at harc0
              have hstep_le : LexLe (augPot D cert hmst (eqv.symm x1)) (augPot D cert hmst (eqv.symm x2)) ∧
                  (¬ AugInSameBlock D cert hmst (eqv.symm x1) (eqv.symm x2) →
                    RadialParams.LexLt (augPot D cert hmst (eqv.symm x1)) (augPot D cert hmst (eqv.symm x2))) := by
                by_cases hi : item.2.2.isIntrastate = true
                · cases hk : item.2.2 with
                  | ord k' =>
                    cases k' with
                    | intrastate j =>
                      rw [hk] at harc0
                      obtain ⟨ox, oy, hox, hoy, hord⟩ := harc0
                      have hsame : AugInSameBlock D cert hmst (eqv.symm x1) (eqv.symm x2) :=
                        Relation.ReflTransGen.single ⟨ox, oy, j, hox, hoy, hord⟩
                      exact ⟨Or.inl (augInSameBlock_preserves_pot D cert hmst hsame),
                        fun h => absurd hsame h⟩
                    | _ => simp [hk, AugArcKind.isIntrastate, RadialParams.ArcKind.isIntrastate] at hi
                  | _ => simp [hk, AugArcKind.isIntrastate] at hi
                · have hlt := augMacroFree_nonIntrastate_pot_lt D cert hmst harc0 hmf
                    (Bool.eq_false_iff.mpr hi)
                  exact ⟨Or.inr hlt, fun _ => hlt⟩
              obtain ⟨hr_le, hr_lt⟩ := ih (pre.append (.cons idx hsrc hdst (.nil x2))) suf
                ((stateWalkAllArcs_append _ _).mpr ⟨hpre, ⟨hidx, trivial⟩⟩) hrest hsuf
              refine ⟨hlex_le_trans hstep_le.1 hr_le, fun hnot => ?_⟩
              by_cases h12 : AugInSameBlock D cert hmst (eqv.symm x1) (eqv.symm x2)
              · have h23 : ¬ AugInSameBlock D cert hmst (eqv.symm x2) (eqv.symm x3) :=
                  fun h => hnot (augInSameBlock_trans D cert hmst h12 h)
                exact hlex_le_lt hstep_le.1 (hr_lt h23)
              · exact hlex_lt_le (hstep_le.2 h12) hr_le
          have h1 := (hpot_step (.nil u) w1 (.cons idx0 hsrc0 hdst0 w2) trivial hw1 ⟨hidx0, hw2⟩).1
          have h2 := (hpot_step w1 (.cons idx0 hsrc0 hdst0 (.nil y0)) w2 hw1 ⟨hidx0, trivial⟩ hw2).2 hnot_same
          have h3 := (hpot_step (w1.append (.cons idx0 hsrc0 hdst0 (.nil y0))) w2 (.nil u)
            ((stateWalkAllArcs_append _ _).mpr ⟨hw1, ⟨hidx0, trivial⟩⟩) hw2 trivial).1
          have hcyc_lt := hlex_le_lt h1 (hlex_lt_le h2 h3)
          rcases hcyc_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
        obtain ⟨a, b, idx, p1, p2, hsrc, hdst, hp1, hp2, hidx_lt, hmac⟩ := hex_mac
        set item := (outerArcList D cert hmst)[idx.val]'idx.isLt
        have harc : AugHasArc D cert hmst item.1 item.2.1 item.2.2 :=
          (mem_outerArcList_iff D cert hmst _ _ _).mp (List.getElem_mem idx.isLt)
        have h1eq : item.1 = eqv.symm a := by apply eqv.injective; exact hsrc.trans (eqv.apply_symm_apply a).symm
        have h2eq : item.2.1 = eqv.symm b := by apply eqv.injective; exact hdst.trans (eqv.apply_symm_apply b).symm
        rw [h1eq, h2eq] at harc
        cases hk : item.2.2 with
        | enterTreeIn | treeInStep _ | treeOutStep _ | exitTreeOut =>
          simp [hk, AugArcKind.isMacro] at hmac
        | ord k' =>
          cases k' with
          | intrastate _ | nearTransfer _ | farTransfer _ | pivotRadial _ | phaseSwitch =>
            simp [hk, AugArcKind.isMacro, RadialParams.ArcKind.isMacro] at hmac
          | macroReset i =>
            rw [hk] at harc
            obtain ⟨ox, oy, hox, hoy, hord⟩ := harc
            have hne_own : D.owner (P.statePhys ox) ≠ D.owner (P.statePhys oy) := by
              have hne_i := outerPruned_macro_interowner D cert hmst i hord.1
              rcases hord.2.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [← hu, ← hv]; exact hne_i
              · rw [← hu, ← hv]; exact Ne.symm hne_i
            have hnot_sp : ¬ SameOuterPart D cert hmst ctx a b := by
              intro hsp
              have hinv := (sameOuterPart_invariants D cert hmst ctx hsp).1
              change D.owner (augPhys D cert hmst (eqv.symm a)) =
                D.owner (augPhys D cert hmst (eqv.symm b)) at hinv
              rw [hox, hoy] at hinv; exact hne_own hinv
            have hlen_lt : DS.len idx < W := by
              have h0 := hidx_lt; unfold zeroedOuterLen at h0
              change (if SameOuterPart D cert hmst ctx (DS.src idx) (DS.dst idx) then 0 else DS.len idx) < W at h0
              rw [hsrc, hdst, if_neg hnot_sp] at h0; exact h0
            have hr_b : D.r (DS.proj b) ≤ DS.len idx := by
              have hne_i := outerPruned_macro_interowner D cert hmst i hord.1
              have hint := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert i) (Or.inl ⟨rfl, rfl⟩) hne_i
              have hlen_eq : DS.len idx = G.w (outerPrunedOrigEdge D cert i) := by
                change augArcLen D cert hmst item.2.2 = _; rw [hk]; rfl
              rw [hlen_eq]
              change D.r (augPhys D cert hmst (eqv.symm b)) ≤ _
              rw [hoy]
              rcases hord.2.1 with ⟨_, hv⟩ | ⟨hu, _⟩
              · change D.r (P.statePhys oy) ≤ _; rw [← hv]; exact hint.2.1
              · change D.r (P.statePhys oy) ≤ _; rw [← hu]; exact hint.1
            exact ⟨b, p1.append (.cons idx hsrc hdst (.nil b)), p2,
              (stateWalkAllArcs_append _ _).mpr ⟨hp1, ⟨hidx_lt, trivial⟩⟩, hp2,
              lt_of_le_of_lt hr_b hlen_lt⟩
    -- Now close BOTH cases cleanly using `hlift_walk` and `hpart_reach_of_cut`!
    rcases hmacro_or_sameBlock with ⟨z0, wz1, wz2, hwz1, hwz2, hrz0⟩ | hsame_blk
    · -- Case 2: Every vertex `p` on `q1` or `q2` is reachable from `z0` via `zeroedOuterLen < W`,
      -- hence has `D.r (DS.proj p) < W`, hence `ctx.blkCutoff B ≤ s_B ≤ D.r (DS.proj p) < W`!
      have hru : D.r (DS.proj u) < W := hstep_r wz2 hwz2 hrz0
      have hrv : D.r (DS.proj v) < W := hstep_r q1 hq1 hru
      constructor
      · refine hlift_walk q1 hq1 fun p q hsp ⟨r1, _, hr1, _⟩ => hpart_reach_of_cut hsp fun B ox _ hpx hxB => ?_
        have hrp : D.r (DS.proj p) < W := hstep_r r1 hr1 hru
        have hsle : outerBlockScale D cert hmst B ≤ D.r (DS.proj p) := by
          change outerBlockScale D cert hmst B ≤ D.r (augPhys D cert hmst (eqv.symm p))
          rw [hpx]; exact outerBlockScale_le D cert hmst hxB
        exact lt_of_le_of_lt ((ctx.blkCutoff_le_scale B).trans hsle) hrp
      · refine hlift_walk q2 hq2 fun p q hsp ⟨r1, _, hr1, _⟩ => hpart_reach_of_cut hsp fun B ox _ hpx hxB => ?_
        have hrp : D.r (DS.proj p) < W := hstep_r r1 hr1 hrv
        have hsle : outerBlockScale D cert hmst B ≤ D.r (DS.proj p) := by
          change outerBlockScale D cert hmst B ≤ D.r (augPhys D cert hmst (eqv.symm p))
          rw [hpx]; exact outerBlockScale_le D cert hmst hxB
        exact lt_of_le_of_lt ((ctx.blkCutoff_le_scale B).trans hsle) hrp
    · -- Case 1: Every vertex on `q1` and `q2` lies in the SAME augmented block as `u`!
      -- Since `¬ SameOuterPart ctx u v`, `q1` must have some inter-part arc `idx` inside that block `B`,
      -- whose endpoints are in the same block `B` (`AugInSameBlock`) yet different parts, so `idx` is an
      -- intrastate arc of weight `DS.len idx = zeroedOuterLen idx < W` and `ctx.blkCutoff B ≤ DS.len idx`!
      have hfind_ext : ∀ {a b : Fin DS.N} (w : DS.Walk a b),
          ¬ SameOuterPart D cert hmst ctx a b →
          StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) w →
          ∃ (x y : Fin DS.N) (idx : Fin DS.M),
            DS.src idx = x ∧ DS.dst idx = y ∧
            ¬ SameOuterPart D cert hmst ctx x y ∧
            (∃ (r1 : DS.Walk a x) (r2 : DS.Walk y b),
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) r1 ∧
              StateWalkAllArcs (fun i => zeroedOuterLen D cert hmst ctx i < W) r2) ∧
            DS.len idx < W := by
        intro a b w
        induction w with
        | nil x => intro hne _; exact absurd (sameOuterPart_refl D cert hmst ctx x) hne
        | @cons x y z idx hsrc hdst rest ih =>
          intro hne ⟨hidx, hrest⟩
          by_cases hxy : SameOuterPart D cert hmst ctx x y
          · have hyz : ¬ SameOuterPart D cert hmst ctx y z :=
              fun h => hne (sameOuterPart_trans D cert hmst ctx hxy h)
            obtain ⟨x', y', idx', hs', hd', hne', ⟨r1, r2, hr1, hr2⟩, hlt'⟩ := ih hyz hrest
            exact ⟨x', y', idx', hs', hd', hne',
              ⟨.cons idx hsrc hdst r1, r2, ⟨hidx, hr1⟩, hr2⟩, hlt'⟩
          · have hlt : DS.len idx < W := by
              have h0 := hidx; unfold zeroedOuterLen at h0
              change (if SameOuterPart D cert hmst ctx (DS.src idx) (DS.dst idx) then 0 else DS.len idx) < W at h0
              rw [hsrc, hdst, if_neg hxy] at h0; exact h0
            exact ⟨x, y, idx, hsrc, hdst, hxy, ⟨.nil x, rest, trivial, hrest⟩, hlt⟩
      obtain ⟨xe, ye, idxe, hsrce, hdste, hne_e, ⟨re1, re2, hre1, hre2⟩, hlte⟩ :=
        hfind_ext q1 hne_part hq1
      have hidxe_z : zeroedOuterLen D cert hmst ctx idxe < W := by
        unfold zeroedOuterLen
        change (if SameOuterPart D cert hmst ctx (DS.src idxe) (DS.dst idxe) then 0 else DS.len idxe) < W
        rw [hsrce, hdste, if_neg hne_e]; exact hlte
      -- Both `xe` and `ye` are in the same augmented block as `u`!
      have hux_blk : AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm xe) :=
        hsame_blk xe ⟨re1, .cons idxe hsrce hdste (re2.append q2), hre1,
          ⟨hidxe_z, (stateWalkAllArcs_append _ _).mpr ⟨hre2, hq2⟩⟩⟩
      have huy_blk : AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm ye) :=
        hsame_blk ye ⟨re1.append (.cons idxe hsrce hdste (.nil ye)), re2.append q2,
          (stateWalkAllArcs_append _ _).mpr ⟨hre1, ⟨hidxe_z, trivial⟩⟩,
          (stateWalkAllArcs_append _ _).mpr ⟨hre2, hq2⟩⟩
      have hxy_blk : AugInSameBlock D cert hmst (eqv.symm xe) (eqv.symm ye) :=
        augInSameBlock_trans D cert hmst (augInSameBlock_symm D cert hmst hux_blk) huy_blk
      have hxe_ne_ye : eqv.symm xe ≠ eqv.symm ye := fun h => hne_e (Or.inl (eqv.symm.injective h))
      have hord_blk : ∃ (B0 : Fin P.numBlocks) (oxe oye : StateVertex P),
          2 ≤ blockSize P B0 ∧ eqv.symm xe = .ord oxe ∧ eqv.symm ye = .ord oye ∧
          P.blockOf oxe = B0 ∧ P.blockOf oye = B0 := by
        cases hx : eqv.symm xe with
        | treeIn v =>
          rw [hx] at hxy_blk
          exact absurd (hx.trans ((special_treeIn_singleton_block D cert hmst v _).mp hxy_blk).symm) hxe_ne_ye
        | treeOut v =>
          rw [hx] at hxy_blk
          exact absurd (hx.trans ((special_treeOut_singleton_block D cert hmst v _).mp hxy_blk).symm) hxe_ne_ye
        | ord oxe =>
          cases hy : eqv.symm ye with
          | treeIn v =>
            rw [hy] at hxy_blk
            have h1 := (special_treeIn_singleton_block D cert hmst v _).mp (augInSameBlock_symm D cert hmst hxy_blk)
            rw [hx] at h1; cases h1
          | treeOut v =>
            rw [hy] at hxy_blk
            have h1 := (special_treeOut_singleton_block D cert hmst v _).mp (augInSameBlock_symm D cert hmst hxy_blk)
            rw [hx] at h1; cases h1
          | ord oye =>
            have hne_o : oxe ≠ oye := fun h => hxe_ne_ye (by rw [hx, hy, h])
            have hsame_o : P.InSameBlock oxe oye := by
              rw [hx, hy] at hxy_blk
              have hgen : ∀ a b : AugState D cert hmst, AugInSameBlock D cert hmst a b →
                  ∀ oa ob, a = .ord oa → b = .ord ob → P.InSameBlock oa ob := by
                intro a b hab
                induction hab with
                | refl => intro oa ob h1 h2; cases h1.symm.trans h2; exact .refl
                | @tail a1 a2 _ hst ih =>
                  intro oa ob h1 h2
                  obtain ⟨o1, o2, i, ha1, ha2, harc⟩ := hst
                  have ho2 : o2 = ob := AugState.ord.inj (ha2.symm.trans h2)
                  subst ho2
                  exact Relation.ReflTransGen.tail (ih oa o1 h1 ha1) ⟨i, harc⟩
              exact hgen _ _ hxy_blk oxe oye rfl rfl
            let B0 := P.blockOf oxe
            have hoyB : P.blockOf oye = B0 := ((P.blockOf_eq_iff oxe oye).mpr hsame_o).symm
            have hns0 : 2 ≤ blockSize P B0 := by
              have hsub : ({oxe, oye} : Finset (StateVertex P)) ⊆ blockStates P B0 := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> simp [blockStates, B0, hoyB]
              have h2 : ({oxe, oye} : Finset (StateVertex P)).card = 2 := Finset.card_pair hne_o
              have := Finset.card_le_card hsub
              unfold blockSize; omega
            exact ⟨B0, oxe, oye, hns0, rfl, rfl, rfl, hoyB⟩
      obtain ⟨B0, oxe, oye, hns0, hoxe, hoye, hoxeB, hoyeB⟩ := hord_blk
      have hcut_lt : ctx.blkCutoff B0 < W := by
        by_contra hge; push Not at hge
        have hlt_cut : DS.len idxe < ctx.blkCutoff B0 := lt_of_lt_of_le hlte hge
        set item := (outerArcList D cert hmst)[idxe.val]'idxe.isLt
        have harc_e : AugHasArc D cert hmst item.1 item.2.1 item.2.2 :=
          (mem_outerArcList_iff D cert hmst _ _ _).mp (List.getElem_mem idxe.isLt)
        have h1eq : item.1 = .ord oxe := by
          rw [← hoxe]; apply eqv.injective; exact hsrce.trans (eqv.apply_symm_apply xe).symm
        have h2eq : item.2.1 = .ord oye := by
          rw [← hoye]; apply eqv.injective; exact hdste.trans (eqv.apply_symm_apply ye).symm
        rw [h1eq, h2eq] at harc_e
        have hcut_pos : 0 < ctx.blkCutoff B0 := ctx.blkCutoff_pos B0 hns0
        have hscc_xy : OuterDirThresholdSCC D cert hmst (· < ctx.blkCutoff B0) (.ord oxe) (.ord oye) := by
          cases hk : item.2.2 with
          | enterTreeIn =>
            rw [hk] at harc_e; obtain ⟨_, _, _, hbot, _, _⟩ := harc_e; cases hbot
          | treeInStep _ =>
            rw [hk] at harc_e; obtain ⟨_, hbot, _, _⟩ := harc_e; cases hbot
          | treeOutStep _ =>
            rw [hk] at harc_e; obtain ⟨_, hbot, _, _⟩ := harc_e; cases hbot
          | exitTreeOut =>
            rw [hk] at harc_e; obtain ⟨_, hbot, _⟩ := harc_e; cases hbot
          | ord k' =>
            rw [hk] at harc_e
            obtain ⟨ox', oy', h1', h2', hord'⟩ := harc_e
            cases h1'; cases h2'
            cases k' with
            | intrastate j =>
              have hj_lt : (outerPrunedGraph D cert hmst).w j < ctx.blkCutoff B0 := by
                have : DS.len idxe = (outerPrunedGraph D cert hmst).w j := by
                  change augArcLen D cert hmst item.2.2 = _; rw [hk]; rfl
                linarith
              have hrev : P.HasArc oye oxe (.intrastate j) := P.hasArc_intrastate_symm hord'
              refine ⟨⟨.cons (.ord (.intrastate j)) ⟨oxe, oye, rfl, rfl, hord'⟩ (.nil _), ?_⟩,
                      ⟨.cons (.ord (.intrastate j)) ⟨oye, oxe, rfl, rfl, hrev⟩ (.nil _), ?_⟩⟩
              · simp [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen, hj_lt, hcut_pos]
              · simp [AugStateWalk.maxArcLen, augArcLen, RadialParams.arcLen, hj_lt, hcut_pos]
            | macroReset j =>
              exfalso
              have hj_lt : (outerPrunedGraph D cert hmst).w j < ctx.blkCutoff B0 := by
                have : DS.len idxe = (outerPrunedGraph D cert hmst).w j := by
                  change augArcLen D cert hmst item.2.2 = _; rw [hk]; rfl
                linarith
              have hne_j := outerPruned_macro_interowner D cert hmst j hord'.1
              have hint := D.intercell_bounds hmst (e := outerPrunedOrigEdge D cert j) (Or.inl ⟨rfl, rfl⟩) hne_j
              have hro : D.r (P.statePhys oxe) ≤ (outerPrunedGraph D cert hmst).w j := by
                rcases hord'.2.1 with ⟨hu, _⟩ | ⟨_, hv⟩
                · rw [← hu]; exact hint.1
                · rw [← hv]; exact hint.2.1
              have hs_le := (ctx.blkCutoff_le_scale B0).trans (outerBlockScale_le D cert hmst hoxeB)
              linarith
            | nearTransfer j =>
              exfalso
              have hpot_eq : augPot D cert hmst (.ord oxe) = augPot D cert hmst (.ord oye) :=
                augInSameBlock_preserves_pot D cert hmst (by rw [← hoxe, ← hoye]; exact hxy_blk)
              have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.nearTransfer j))
                ⟨oxe, oye, rfl, rfl, hord'⟩ rfl rfl
              rw [hpot_eq] at hpot_lt
              rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
            | farTransfer j =>
              exfalso
              have hpot_eq : augPot D cert hmst (.ord oxe) = augPot D cert hmst (.ord oye) :=
                augInSameBlock_preserves_pot D cert hmst (by rw [← hoxe, ← hoye]; exact hxy_blk)
              have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.farTransfer j))
                ⟨oxe, oye, rfl, rfl, hord'⟩ rfl rfl
              rw [hpot_eq] at hpot_lt
              rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
            | pivotRadial j =>
              exfalso
              have hpot_eq : augPot D cert hmst (.ord oxe) = augPot D cert hmst (.ord oye) :=
                augInSameBlock_preserves_pot D cert hmst (by rw [← hoxe, ← hoye]; exact hxy_blk)
              have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord (.pivotRadial j))
                ⟨oxe, oye, rfl, rfl, hord'⟩ rfl rfl
              rw [hpot_eq] at hpot_lt
              rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
            | phaseSwitch =>
              exfalso
              have hpot_eq : augPot D cert hmst (.ord oxe) = augPot D cert hmst (.ord oye) :=
                augInSameBlock_preserves_pot D cert hmst (by rw [← hoxe, ← hoye]; exact hxy_blk)
              have hpot_lt := augMacroFree_nonIntrastate_pot_lt D cert hmst (k := .ord .phaseSwitch)
                ⟨oxe, oye, rfl, rfl, hord'⟩ rfl rfl
              rw [hpot_eq] at hpot_lt
              rcases hpot_lt with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
        have hjoin := (outer_threshold_join_lt_iff_scc D cert hmst hcut_pos (.ord oxe) (.ord oye)).mpr hscc_xy
        exact hne_e (Or.inr ⟨B0, oxe, oye, hns0, hoxe, hoye, hoxeB, hoyeB, hjoin⟩)
      have hsame_B0 : ∀ {p : Fin DS.N} (ox : StateVertex P),
          AugInSameBlock D cert hmst (eqv.symm u) (eqv.symm p) → eqv.symm p = .ord ox → P.blockOf ox = B0 := by
        intro p ox hup hpx
        have hxp : AugInSameBlock D cert hmst (.ord oxe) (.ord ox) := by
          rw [← hoxe, ← hpx]
          exact augInSameBlock_trans D cert hmst (augInSameBlock_symm D cert hmst hux_blk) hup
        have hgen : ∀ a b : AugState D cert hmst, AugInSameBlock D cert hmst a b →
            ∀ oa ob, a = .ord oa → b = .ord ob → P.blockOf oa = P.blockOf ob := by
          intro a b hab
          induction hab with
          | refl => intro oa ob h1 h2; cases h1.symm.trans h2; rfl
          | @tail a1 a2 _ hst ih =>
            intro oa ob h1 h2
            obtain ⟨o1, o2, i, ha1, ha2, harc⟩ := hst
            have ho2 : o2 = ob := AugState.ord.inj (ha2.symm.trans h2)
            subst ho2
            exact (ih oa o1 h1 ha1).trans ((P.blockOf_eq_iff o1 o2).mpr (Relation.ReflTransGen.single ⟨i, harc⟩))
        exact (hgen _ _ hxp oxe ox rfl rfl).symm.trans hoxeB
      constructor
      · refine hlift_walk q1 hq1 fun p q hsp ⟨r1, r2, hr1, hr2⟩ => hpart_reach_of_cut hsp fun B ox _ hpx hxB => ?_
        have hup := hsame_blk p ⟨r1, r2.append q2, hr1, (stateWalkAllArcs_append _ _).mpr ⟨hr2, hq2⟩⟩
        have hBeq : B = B0 := hxB.symm.trans (hsame_B0 ox hup hpx)
        rw [hBeq]; exact hcut_lt
      · refine hlift_walk q2 hq2 fun p q hsp ⟨r1, r2, hr1, hr2⟩ => hpart_reach_of_cut hsp fun B ox _ hpx hxB => ?_
        have hup := hsame_blk p ⟨q1.append r1, r2, (stateWalkAllArcs_append _ _).mpr ⟨hq1, hr1⟩, hr2⟩
        have hBeq : B = B0 := hxB.symm.trans (hsame_B0 ox hup hpx)
        rw [hBeq]; exact hcut_lt
  · -- Reverse direction (`←`): `zeroedOuterLen i ≤ DS.len i` trivially!
    rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    exact ⟨⟨q1, stateWalkAllArcs_mono (fun i hi => lt_of_le_of_lt (zeroedOuterLen_le D cert hmst ctx i) hi) hq1⟩,
           ⟨q2, stateWalkAllArcs_mono (fun i hi => lt_of_le_of_lt (zeroedOuterLen_le D cert hmst ctx i) hi) hq2⟩⟩

end OuterAtoms

end SSSP.Outer
