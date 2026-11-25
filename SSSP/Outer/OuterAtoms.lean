import SSSP.Outer.OuterGridCtx
import SSSP.Local.Substitution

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

/-! ## Section 4a: Outer Parts and Replaceable Atoms -/

section OuterPartAtoms

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (ctx : OuterGridCtx D cert hmst)

/-- Setoid of `SameOuterPart` on `Fin (outerStateGraph D cert hmst).N`. -/
def outerPartSetoid : Setoid (Fin (outerStateGraph D cert hmst).N) where
  r := SameOuterPart D cert hmst ctx
  iseqv := ⟨sameOuterPart_refl D cert hmst ctx,
            fun h => sameOuterPart_symm D cert hmst ctx h,
            fun h1 h2 => sameOuterPart_trans D cert hmst ctx h1 h2⟩

noncomputable def outerNumParts : ℕ := by
  classical exact Fintype.card (Quotient (outerPartSetoid D cert hmst ctx))

noncomputable def outerPartEquiv :
    Quotient (outerPartSetoid D cert hmst ctx) ≃ Fin (outerNumParts D cert hmst ctx) := by
  classical exact Fintype.equivFin _

noncomputable def outerPartOf (u : Fin (outerStateGraph D cert hmst).N) :
    Fin (outerNumParts D cert hmst ctx) :=
  outerPartEquiv D cert hmst ctx (Quotient.mk (outerPartSetoid D cert hmst ctx) u)

theorem outerPartOf_surj : Function.Surjective (outerPartOf D cert hmst ctx) := by
  intro p
  obtain ⟨u, hu⟩ := Quotient.exists_rep ((outerPartEquiv D cert hmst ctx).symm p)
  refine ⟨u, ?_⟩
  unfold outerPartOf
  rw [hu, Equiv.apply_symm_apply]

theorem outerPartOf_eq_iff (u v : Fin (outerStateGraph D cert hmst).N) :
    outerPartOf D cert hmst ctx u = outerPartOf D cert hmst ctx v ↔
      SameOuterPart D cert hmst ctx u v := by
  unfold outerPartOf
  rw [(outerPartEquiv D cert hmst ctx).injective.eq_iff]
  exact Quotient.eq (r := outerPartSetoid D cert hmst ctx)

/-- Finset of states belonging to outer part `p`. -/
noncomputable def outerPartStates (p : Fin (outerNumParts D cert hmst ctx)) :
    Finset (Fin (outerStateGraph D cert hmst).N) :=
  Finset.univ.filter fun u => outerPartOf D cert hmst ctx u = p

theorem mem_outerPartStates_iff {u : Fin (outerStateGraph D cert hmst).N}
    {p : Fin (outerNumParts D cert hmst ctx)} :
    u ∈ outerPartStates D cert hmst ctx p ↔ outerPartOf D cert hmst ctx u = p := by
  simp [outerPartStates]

theorem outerPartStates_nonempty (p : Fin (outerNumParts D cert hmst ctx)) :
    (outerPartStates D cert hmst ctx p).Nonempty := by
  obtain ⟨u, hu⟩ := outerPartOf_surj D cert hmst ctx p
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

/-- Part `p` is a replaceable atom iff it contains at least 2 states. -/
noncomputable def outerIsAtom (p : Fin (outerNumParts D cert hmst ctx)) : Bool :=
  decide (2 ≤ (outerPartStates D cert hmst ctx p).card)

theorem outerPart_singleton_unique (p : Fin (outerNumParts D cert hmst ctx))
    (hs : outerIsAtom D cert hmst ctx p = false)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (hu : outerPartOf D cert hmst ctx u = p) (hv : outerPartOf D cert hmst ctx v = p) :
    u = v := by
  have hlt : (outerPartStates D cert hmst ctx p).card < 2 := by
    simp only [outerIsAtom, decide_eq_false_iff_not, not_le] at hs; exact hs
  by_contra hne
  have hsub : ({u, v} : Finset _) ⊆ outerPartStates D cert hmst ctx p := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have h2 := Finset.card_pair hne
  have := Finset.card_le_card hsub
  omega

/-- Every atom part (`|p| ≥ 2`) lies inside a unique nonsingleton positive ordinary block `B`
with `< b` states. -/
theorem outerAtom_block_exists {p : Fin (outerNumParts D cert hmst ctx)}
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ∃ B : Fin (outerRadialParams D cert hmst).numBlocks,
      2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
      (∀ u : Fin (outerStateGraph D cert hmst).N, outerPartOf D cert hmst ctx u = p →
        ∃ ou : StateVertex (outerRadialParams D cert hmst),
          (outerStateEquiv D cert hmst).symm u = .ord ou ∧
          (outerRadialParams D cert hmst).blockOf ou = B) ∧
      (outerPartStates D cert hmst ctx p).card < b := by
  have h2 : 2 ≤ (outerPartStates D cert hmst ctx p).card := by
    simpa [outerIsAtom] using hp
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (outerPartStates D cert hmst ctx p).card)
  have hsame : SameOuterPart D cert hmst ctx u v :=
    (outerPartOf_eq_iff D cert hmst ctx u v).mp ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  rcases hsame with rfl | ⟨B, ou, ov, hns, hou, hov, houB, hovB, _⟩
  · exact absurd rfl huv
  · refine ⟨B, hns, ?_, ?_⟩
    · intro w hw
      have hsw : SameOuterPart D cert hmst ctx u w :=
        (outerPartOf_eq_iff D cert hmst ctx u w).mp ((Finset.mem_filter.mp hu).2.trans hw.symm)
      rcases hsw with rfl | ⟨B', ou', ow', _, hou', how', houB', howB', _⟩
      · exact ⟨ou, hou, houB⟩
      · have heq_o : ou = ou' := AugState.ord.inj (hou.symm.trans hou')
        subst heq_o
        have hBeq : B = B' := houB.symm.trans houB'
        subst hBeq
        exact ⟨ow', how', howB'⟩
    · have hspec := outer_subthreshold_atom_spec D cert hmst hns (ctx.blkCutoff_le_scale B) houB
      have hcard_lt : (Finset.univ.filter fun y =>
          OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ou) y).card < b := by
        convert hspec.2.2.2.2
      have hsub : (outerPartStates D cert hmst ctx p).image (outerStateEquiv D cert hmst).symm ⊆
          Finset.univ.filter fun y => OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ou) y := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hu_p : outerPartOf D cert hmst ctx u = p := (mem_outerPartStates_iff D cert hmst ctx).mp hu
        have hw_p : outerPartOf D cert hmst ctx w = p := (mem_outerPartStates_iff D cert hmst ctx).mp hw
        have hsw : SameOuterPart D cert hmst ctx u w :=
          (outerPartOf_eq_iff D cert hmst ctx u w).mp (hu_p.trans hw_p.symm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hsw with rfl | ⟨B', ou', ow', _, hou', how', houB', _, hconn'⟩
        · rw [hou]; exact Relation.ReflTransGen.refl
        · have heq_o : ou = ou' := AugState.ord.inj (hou.symm.trans hou')
          subst heq_o
          have hBeq : B = B' := houB.symm.trans houB'
          subst hBeq
          rw [how']; exact hconn'
      calc (outerPartStates D cert hmst ctx p).card
          = ((outerPartStates D cert hmst ctx p).image (outerStateEquiv D cert hmst).symm).card :=
            (Finset.card_image_of_injective _ (outerStateEquiv D cert hmst).symm.injective).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ < b := hcard_lt

/-- Ordinary block `B` containing atom part `p`. -/
noncomputable def outerAtomBlock (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : Fin (outerRadialParams D cert hmst).numBlocks :=
  (outerAtom_block_exists D cert hmst ctx hp).choose

theorem outerAtomBlock_spec (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    2 ≤ blockSize (outerRadialParams D cert hmst) (outerAtomBlock D cert hmst ctx p hp) ∧
    (∀ u : Fin (outerStateGraph D cert hmst).N, outerPartOf D cert hmst ctx u = p →
      ∃ ou : StateVertex (outerRadialParams D cert hmst),
        (outerStateEquiv D cert hmst).symm u = .ord ou ∧
        (outerRadialParams D cert hmst).blockOf ou = outerAtomBlock D cert hmst ctx p hp) ∧
    (outerPartStates D cert hmst ctx p).card < b :=
  (outerAtom_block_exists D cert hmst ctx hp).choose_spec

/-- Cutoff `t_B > 0` for atom part `p`. -/
noncomputable def outerAtomCutoff (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : ℝ :=
  ctx.blkCutoff (outerAtomBlock D cert hmst ctx p hp)

theorem outerAtomCutoff_pos (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    0 < outerAtomCutoff D cert hmst ctx p hp :=
  ctx.blkCutoff_pos _ (outerAtomBlock_spec D cert hmst ctx p hp).1

/-- Bijection between states in atom part `p` and `Fin (outerPartStates p).card`. -/
noncomputable def outerAtomVertEquiv (p : Fin (outerNumParts D cert hmst ctx)) :
    { u : Fin (outerStateGraph D cert hmst).N // outerPartOf D cert hmst ctx u = p } ≃
      Fin (outerPartStates D cert hmst ctx p).card := by
  classical
  exact Fintype.equivFinOfCardEq (by unfold outerPartStates; convert Fintype.card_subtype _)

/-- Internal arcs of `outerStateGraph` with both endpoints in atom `p` (distinct endpoints). -/
noncomputable def outerAtomArcList (p : Fin (outerNumParts D cert hmst ctx)) :
    List (Fin (outerStateGraph D cert hmst).M) :=
  (List.finRange (outerStateGraph D cert hmst).M).filter fun e =>
    decide (outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p ∧
            outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p ∧
            (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e)

theorem outerAtomArcList_nodup (p : Fin (outerNumParts D cert hmst ctx)) :
    (outerAtomArcList D cert hmst ctx p).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_outerAtomArcList_iff (p : Fin (outerNumParts D cert hmst ctx))
    (e : Fin (outerStateGraph D cert hmst).M) :
    e ∈ outerAtomArcList D cert hmst ctx p ↔
      outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p ∧
      outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p ∧
      (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e := by
  simp [outerAtomArcList]

/-- Internal undirected positive-weighted multigraph of atom part `p`, containing ALL
non-self-loop arcs of `outerStateGraph` with both endpoints in `p` (every such arc is an
intrastate arc, hence positive-weighted and bidirectional!). Defined directly as a structure
so `.n`, `.m`, `.u`, `.v`, `.w` reduce immediately without unfolding proofs. -/
noncomputable def outerAtomMultigraph (p : Fin (outerNumParts D cert hmst ctx)) : Multigraph :=
  { n := (outerPartStates D cert hmst ctx p).card
    m := (outerAtomArcList D cert hmst ctx p).length
    u := fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩
    v := fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩
    w := fun i => (outerStateGraph D cert hmst).len ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)
    w_nonneg := fun i => (outerStateGraph D cert hmst).len_nonneg _
    adj := fun x => (List.finRange (outerAtomArcList D cert hmst ctx p).length).filter fun i =>
      decide (outerAtomVertEquiv D cert hmst ctx p
          ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
           ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩ = x ∨
        outerAtomVertEquiv D cert hmst ctx p
          ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
           ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩ = x)
    adj_mem := fun _ _ => by simp
    adj_nodup := fun _ => (List.nodup_finRange _).filter _
    adj_sum_len := by
      let al := outerAtomArcList D cert hmst ctx p
      let nP := (outerPartStates D cert hmst ctx p).card
      let uFn : Fin al.length → Fin nP := fun i => outerAtomVertEquiv D cert hmst ctx p
        ⟨(outerStateGraph D cert hmst).src (al[i]'i.isLt),
         ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩
      let vFn : Fin al.length → Fin nP := fun i => outerAtomVertEquiv D cert hmst ctx p
        ⟨(outerStateGraph D cert hmst).dst (al[i]'i.isLt),
         ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩
      have hcount : ∀ x : Fin nP,
          ((List.finRange al.length).filter fun i => decide (uFn i = x ∨ vFn i = x)).length =
          ∑ i : Fin al.length, if uFn i = x ∨ vFn i = x then 1 else 0 := by
        intro x
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        rw [show ((List.finRange _).filter _).toFinset =
          Finset.univ.filter (fun i : Fin al.length => uFn i = x ∨ vFn i = x) by ext i; simp]
        rw [Finset.card_filter]
      change ∑ x : Fin nP, ((List.finRange al.length).filter fun i => decide (uFn i = x ∨ vFn i = x)).length ≤ _
      simp_rw [hcount]; rw [Finset.sum_comm]
      calc _ ≤ ∑ _i : Fin al.length, 2 := by
            apply Finset.sum_le_sum; intro i _
            calc _ ≤ ∑ x : Fin nP, ((if uFn i = x then 1 else 0) + (if vFn i = x then 1 else 0)) := by
                  apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
              _ = 2 := by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]
        _ = 2 * al.length := by simp [mul_comm] }

theorem outerAtomMultigraph_w_pos (p : Fin (outerNumParts D cert hmst ctx))
    (i : Fin (outerAtomMultigraph D cert hmst ctx p).m) :
    0 < (outerAtomMultigraph D cert hmst ctx p).w i := by
  have hmem := (mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)
  have hsp : SameOuterPart D cert hmst ctx
      ((outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt))
      ((outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) :=
    (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hmem.1.trans hmem.2.1.symm)
  obtain ⟨_, _, _, j, _, _, _, _, _, _, hlen⟩ :=
    sameOuterPart_internal_arc_isIntrastate D cert hmst ctx hmem.2.2 hsp
  change 0 < (outerStateGraph D cert hmst).len ((outerAtomArcList D cert hmst ctx p)[i.val]'i.isLt)
  rw [hlen]; exact (outerPrunedGraph D cert hmst).w_pos j

theorem outerAtomMultigraph_connected (p : Fin (outerNumParts D cert hmst ctx)) :
    ∀ x y : Fin (outerAtomMultigraph D cert hmst ctx p).n,
      (outerAtomMultigraph D cert hmst ctx p).Reachable x y := by
  intro x y
  let M_atom := outerAtomMultigraph D cert hmst ctx p
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  let DS := outerStateGraph D cert hmst
  let al := outerAtomArcList D cert hmst ctx p
  let ux := (eqP.symm x).1
  let uy := (eqP.symm y).1
  have hux : outerPartOf D cert hmst ctx ux = p := (eqP.symm x).2
  have huy : outerPartOf D cert hmst ctx uy = p := (eqP.symm y).2
  have hsp : SameOuterPart D cert hmst ctx ux uy := (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hux.trans huy.symm)
  rcases hsp with hxy | ⟨B, ox, oy, hns, hox, hoy, hxB, hyB, hconnJ⟩
  · have : x = y := by apply eqP.symm.injective; exact Subtype.ext hxy
    subst this; exact M_atom.reachable_refl x
  · have hgen : ∀ v : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord ox)) v →
        ∃ (ov : StateVertex (outerRadialParams D cert hmst))
          (hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ov)) = p),
          v = .inl (.ord ov) ∧
          M_atom.Reachable x (eqP ⟨outerStateEquiv D cert hmst (.ord ov), hv_p⟩) := by
      intro v hv
      induction hv with
      | refl =>
        have hux_eq : outerStateEquiv D cert hmst (.ord ox) = ux := by
          rw [← hox]; exact (outerStateEquiv D cert hmst).apply_symm_apply ux
        have hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ox)) = p := by
          rw [hux_eq]; exact hux
        refine ⟨ox, hv_p, rfl, ?_⟩
        have hx_eq : eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩ = x := by
          apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hux_eq
        rw [hx_eq]; exact M_atom.reachable_refl x
      | @tail a c hpre hstep ih =>
        obtain ⟨oa, hoa_p, rfl, hreach_a⟩ := ih
        have hoaB : (outerRadialParams D cert hmst).blockOf oa = B := by
          obtain ⟨oa', h1, h2⟩ := outerJoinConnected_block_isol D cert hmst
            (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hzB hth)
            hxB hpre
          cases h1; exact h2
        cases c with
        | inr q =>
          obtain ⟨_, th, hth, hlt⟩ := hstep
          exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hoaB hth)
        | inl zc =>
          cases zc with
          | treeIn _ => simp [OuterJoinEdge] at hstep
          | treeOut _ => simp [OuterJoinEdge] at hstep
          | ord oc =>
            obtain ⟨w, hbm, hw_lt⟩ := hstep
            obtain ⟨j, harc_j, hw_j⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
            have hocB : (outerRadialParams D cert hmst).blockOf oc = B :=
              (((outerRadialParams D cert hmst).blockOf_eq_iff oa oc).mpr
                (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans hoaB
            have hpre' : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oc) :=
              Relation.ReflTransGen.tail hpre ⟨w, hbm, hw_lt⟩
            have hoc_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord oc)) = p := by
              have hsp_ac : SameOuterPart D cert hmst ctx ux (outerStateEquiv D cert hmst (.ord oc)) :=
                Or.inr ⟨B, ox, oc, hns, hox, by rw [Equiv.symm_apply_apply], hxB, hocB, hpre'⟩
              exact ((outerPartOf_eq_iff D cert hmst ctx _ _).mpr hsp_ac).symm.trans hux
            by_cases hsame_ac : oa = oc
            · subst hsame_ac; exact ⟨oa, hoa_p, rfl, hreach_a⟩
            · have haug : AugHasArc D cert hmst (.ord oa) (.ord oc) (.ord (.intrastate j)) :=
                ⟨oa, oc, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord oa, AugState.ord oc, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = outerStateEquiv D cert hmst (.ord oa) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _
                rw [hidx_eq]
              have he_dst : DS.dst e_ds = outerStateEquiv D cert hmst (.ord oc) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _
                rw [hidx_eq]
              have he_ne : DS.src e_ds ≠ DS.dst e_ds := by
                rw [he_src, he_dst]; intro h; exact hsame_ac (AugState.ord.inj ((outerStateEquiv D cert hmst).injective h))
              have he_mem : e_ds ∈ al := (mem_outerAtomArcList_iff D cert hmst ctx p e_ds).mpr
                ⟨by rw [he_src]; exact hoa_p, by rw [he_dst]; exact hoc_p, he_ne⟩
              obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_mem
              have hstep_m : M_atom.EdgeStep
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oa), hoa_p⟩)
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oc), hoc_p⟩) ⟨k, hk_lt⟩ := by
                left; constructor
                · change eqP ⟨DS.src (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.src (al[k]'hk_lt) = _; rw [hk_eq, he_src])
                · change eqP ⟨DS.dst (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.dst (al[k]'hk_lt) = _; rw [hk_eq, he_dst])
              exact ⟨oc, hoc_p, rfl, M_atom.reachable_trans hreach_a ⟨.cons ⟨k, hk_lt⟩ hstep_m (.nil _)⟩⟩
    obtain ⟨ov, hv_p, hov_eq, hreach⟩ := hgen (.inl (.ord oy)) hconnJ
    cases hov_eq
    have huy_eq : outerStateEquiv D cert hmst (.ord oy) = uy := by
      rw [← hoy]; exact (outerStateEquiv D cert hmst).apply_symm_apply uy
    have hy_eq : eqP ⟨outerStateEquiv D cert hmst (.ord oy), hv_p⟩ = y := by
      apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext huy_eq
    rwa [hy_eq] at hreach

noncomputable def outerAtomGraph (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : PosGraph :=
  { toMultigraph := outerAtomMultigraph D cert hmst ctx p
    n_pos := by
      have h2 : 2 ≤ (outerPartStates D cert hmst ctx p).card := by simpa [outerIsAtom] using hp
      change 1 ≤ (outerPartStates D cert hmst ctx p).card; omega
    w_pos := outerAtomMultigraph_w_pos D cert hmst ctx p
    connected := outerAtomMultigraph_connected D cert hmst ctx p }

set_option maxHeartbeats 800000 in
/-- Every edge of the MST of `outerAtomGraph` has weight strictly less than `outerAtomCutoff`. -/
theorem outerAtom_mst_lt_cutoff (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    let GA := outerAtomGraph D cert hmst ctx p hp
    let mstA : SpanningTree GA.toMultigraph := (buildMST GA.toMultigraph GA.connected GA.n_pos).val
    ∀ e ∈ mstA.edges, GA.w e < outerAtomCutoff D cert hmst ctx p hp := by
  classical
  intro GA mstA
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  let DS := outerStateGraph D cert hmst
  let al := outerAtomArcList D cert hmst ctx p
  let B := outerAtomBlock D cert hmst ctx p hp
  have hBspec := outerAtomBlock_spec D cert hmst ctx p hp
  have hcut_pos : 0 < outerAtomCutoff D cert hmst ctx p hp := outerAtomCutoff_pos D cert hmst ctx p hp
  have hmstA : mstA.IsMST :=
    buildMST_isMST GA.toMultigraph GA.connected GA.n_pos
  refine fun e he => by
    let x := GA.u e
    let y := GA.v e
    let ux := (eqP.symm x).1
    let uy := (eqP.symm y).1
    have hux : outerPartOf D cert hmst ctx ux = p := (eqP.symm x).2
    have huy : outerPartOf D cert hmst ctx uy = p := (eqP.symm y).2
    obtain ⟨ox, hox, hoxB⟩ := hBspec.2.1 ux hux
    obtain ⟨oy, hoy, hoyB⟩ := hBspec.2.1 uy huy
    have hsp : SameOuterPart D cert hmst ctx ux uy := (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hux.trans huy.symm)
    have hconnJ : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oy) := by
      rcases hsp with hxy | ⟨B', ox', oy', _, hox', hoy', hoxB', _, hc'⟩
      · have : ox = oy := AugState.ord.inj (hox.symm.trans (by rw [hxy]; exact hoy))
        subst this; exact Relation.ReflTransGen.refl
      · have heq1 : ox = ox' := AugState.ord.inj (hox.symm.trans hox')
        have heq2 : oy = oy' := AugState.ord.inj (hoy.symm.trans hoy')
        subst heq1; subst heq2
        have hBeq : B = B' := hoxB.symm.trans hoxB'
        subst hBeq; exact hc'
    -- Lift `hconnJ` into a walk in `GA` with `maxEdge < ctx.blkCutoff B`!
    have hgen : ∀ v : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord ox)) v →
        ∃ (ov : StateVertex (outerRadialParams D cert hmst))
          (hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ov)) = p)
          (w : GA.toMultigraph.Walk x (eqP ⟨outerStateEquiv D cert hmst (.ord ov), hv_p⟩)),
          v = .inl (.ord ov) ∧ w.maxEdge < ctx.blkCutoff B := by
      intro v hv
      induction hv with
      | refl =>
        have hux_eq : outerStateEquiv D cert hmst (.ord ox) = ux := by
          rw [← hox]; exact (outerStateEquiv D cert hmst).apply_symm_apply ux
        have hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ox)) = p := by rw [hux_eq]; exact hux
        have hx_eq : eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩ = x := by
          apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hux_eq
        have hnil_ex : ∀ {a b : Fin GA.n}, a = b →
            ∃ w : GA.toMultigraph.Walk a b, w.maxEdge < ctx.blkCutoff B := by
          rintro a _ rfl; exact ⟨.nil a, hcut_pos⟩
        obtain ⟨w0, hw0⟩ := hnil_ex (a := x) (b := eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩) hx_eq.symm
        exact ⟨ox, hv_p, w0, rfl, hw0⟩
      | @tail a c hpre hstep ih =>
        obtain ⟨oa, hoa_p, wpre, rfl, hwpre⟩ := ih
        have hoaB : (outerRadialParams D cert hmst).blockOf oa = B := by
          obtain ⟨oa', h1, h2⟩ := outerJoinConnected_block_isol D cert hmst
            (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hzB hth)
            hoxB hpre
          cases h1; exact h2
        cases c with
        | inr q =>
          obtain ⟨_, th, hth, hlt⟩ := hstep
          exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hoaB hth)
        | inl zc =>
          cases zc with
          | treeIn _ => simp [OuterJoinEdge] at hstep
          | treeOut _ => simp [OuterJoinEdge] at hstep
          | ord oc =>
            obtain ⟨w, hbm, hw_lt⟩ := hstep
            obtain ⟨j, harc_j, hw_j⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
            have hocB : (outerRadialParams D cert hmst).blockOf oc = B :=
              (((outerRadialParams D cert hmst).blockOf_eq_iff oa oc).mpr
                (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans hoaB
            have hpre' : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oc) :=
              Relation.ReflTransGen.tail hpre ⟨w, hbm, hw_lt⟩
            have hoc_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord oc)) = p := by
              have hsp_ac : SameOuterPart D cert hmst ctx ux (outerStateEquiv D cert hmst (.ord oc)) :=
                Or.inr ⟨B, ox, oc, hBspec.1, hox, by rw [Equiv.symm_apply_apply], hoxB, hocB, hpre'⟩
              exact ((outerPartOf_eq_iff D cert hmst ctx _ _).mpr hsp_ac).symm.trans hux
            by_cases hsame_ac : oa = oc
            · subst hsame_ac; exact ⟨oa, hoa_p, wpre, rfl, hwpre⟩
            · have haug : AugHasArc D cert hmst (.ord oa) (.ord oc) (.ord (.intrastate j)) :=
                ⟨oa, oc, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord oa, AugState.ord oc, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = outerStateEquiv D cert hmst (.ord oa) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _; rw [hidx_eq]
              have he_dst : DS.dst e_ds = outerStateEquiv D cert hmst (.ord oc) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _; rw [hidx_eq]
              have he_len : DS.len e_ds = w := by
                rw [← hw_j]
                change augArcLen D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.2 = _
                rw [hidx_eq]; rfl
              have he_ne : DS.src e_ds ≠ DS.dst e_ds := by
                rw [he_src, he_dst]; intro h; exact hsame_ac (AugState.ord.inj ((outerStateEquiv D cert hmst).injective h))
              have he_mem : e_ds ∈ al := (mem_outerAtomArcList_iff D cert hmst ctx p e_ds).mpr
                ⟨by rw [he_src]; exact hoa_p, by rw [he_dst]; exact hoc_p, he_ne⟩
              obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_mem
              have hstep_m : GA.toMultigraph.EdgeStep
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oa), hoa_p⟩)
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oc), hoc_p⟩) ⟨k, hk_lt⟩ := by
                left; constructor
                · change eqP ⟨DS.src (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.src (al[k]'hk_lt) = _; rw [hk_eq, he_src])
                · change eqP ⟨DS.dst (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.dst (al[k]'hk_lt) = _; rw [hk_eq, he_dst])
              have hwk : GA.w ⟨k, hk_lt⟩ = w := by
                change DS.len (al[k]'hk_lt) = w; rw [hk_eq, he_len]
              refine ⟨oc, hoc_p, wpre.append (.cons ⟨k, hk_lt⟩ hstep_m (.nil _)), rfl, ?_⟩
              rw [walk_maxEdge_append wpre (.cons ⟨k, hk_lt⟩ hstep_m (.nil _))]
              refine max_lt hwpre ?_
              simp only [Multigraph.Walk.maxEdge, hwk]
              exact max_lt hw_lt hcut_pos
    obtain ⟨ov, hv_p, wxy, hov_eq, hwxy⟩ := hgen (.inl (.ord oy)) hconnJ
    cases hov_eq
    have huy_eq : outerStateEquiv D cert hmst (.ord oy) = uy := by
      rw [← hoy]; exact (outerStateEquiv D cert hmst).apply_symm_apply uy
    have hy_eq : eqP ⟨outerStateEquiv D cert hmst (.ord oy), hv_p⟩ = y := by
      apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext huy_eq
    have hbt_le : b_T mstA x y ≤ wxy.maxEdge := by
      have hcast : ∀ {a b : Fin GA.n} (hab : a = b) (w : GA.toMultigraph.Walk x a),
          b_T mstA x b ≤ w.maxEdge := by
        rintro a _ rfl w; exact mst_bottleneck_le hmstA w
      exact hcast hy_eq wxy
    have hwe_le : GA.w e ≤ b_T mstA x y := by
      have hmem_e : e ∈ (treePath mstA x y).edgeList := by
        have hsep : CrossesCut GA.toMultigraph (fundamentalCut mstA e) e :=
          Or.inl ⟨u_mem_fundamentalCut mstA e, v_notMem_fundamentalCut mstA he⟩
        exact (mem_treePath_edgeList_iff_separates mstA he x y).mpr hsep
      exact walk_w_le_maxEdge_of_mem_edgeList (treePath mstA x y) hmem_e
    exact lt_of_le_of_lt (hwe_le.trans hbt_le) hwxy

/-- Every atom part `p` (`outerIsAtom p = true`) forms a `ReplaceableAtom G.toMultigraph (outerAtomCutoff p hp)`
whose MST has every edge `< outerAtomCutoff p hp < 2 * outerAtomCutoff p hp`! -/
noncomputable def outerAtom (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp) :=
  { c_pos := outerAtomCutoff_pos D cert hmst ctx p hp
    graph := outerAtomGraph D cert hmst ctx p hp
    proj := fun x => (outerStateGraph D cert hmst).proj ((outerAtomVertEquiv D cert hmst ctx p).symm x).1
    edge_feasible := fun i => by
      have h1 : (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm ((outerAtomGraph D cert hmst ctx p hp).u i)).1 =
          (outerStateGraph D cert hmst).proj
          ((outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) := by
        change (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm (outerAtomVertEquiv D cert hmst ctx p
            ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt), _⟩)).1 = _
        rw [Equiv.symm_apply_apply]
      have h2 : (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm ((outerAtomGraph D cert hmst ctx p hp).v i)).1 =
          (outerStateGraph D cert hmst).proj
          ((outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) := by
        change (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm (outerAtomVertEquiv D cert hmst ctx p
            ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt), _⟩)).1 = _
        rw [Equiv.symm_apply_apply]
      rw [h1, h2]
      exact (outerStateGraph D cert hmst).arc_feasible ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)
    spanTree := (buildMST (outerAtomGraph D cert hmst ctx p hp).toMultigraph
      (outerAtomGraph D cert hmst ctx p hp).connected (outerAtomGraph D cert hmst ctx p hp).n_pos).val
    spanTree_lt_two_c := fun e he => by
      have hlt := outerAtom_mst_lt_cutoff D cert hmst ctx p hp e he
      have hpos := outerAtomCutoff_pos D cert hmst ctx p hp
      linarith }

theorem outerAtom_internal_arc_ge (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true)
    (e : Fin (outerStateGraph D cert hmst).M)
    (hs : outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p)
    (hd : outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p) :
    (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
      (outerAtomVertEquiv D cert hmst ctx p ⟨(outerStateGraph D cert hmst).src e, hs⟩)
      (outerAtomVertEquiv D cert hmst ctx p ⟨(outerStateGraph D cert hmst).dst e, hd⟩) ≤
      ((outerStateGraph D cert hmst).len e : WithTop ℝ) := by
  let DS := outerStateGraph D cert hmst
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  by_cases hself : DS.src e = DS.dst e
  · have hsub : (⟨DS.src e, hs⟩ : { u // outerPartOf D cert hmst ctx u = p }) = ⟨DS.dst e, hd⟩ :=
      Subtype.ext hself
    have hdist0 : (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
        (eqP ⟨DS.dst e, hd⟩) (eqP ⟨DS.dst e, hd⟩) = 0 :=
      Multigraph.dist_self _ _
    change (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
      (eqP ⟨DS.src e, hs⟩) (eqP ⟨DS.dst e, hd⟩) ≤ _
    rw [hsub, hdist0]
    exact WithTop.coe_le_coe.mpr (DS.len_nonneg e)
  · have hmem : e ∈ outerAtomArcList D cert hmst ctx p :=
      (mem_outerAtomArcList_iff D cert hmst ctx p e).mpr ⟨hs, hd, hself⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    have hstep : (outerAtom D cert hmst ctx p hp).graph.toMultigraph.EdgeStep
        (eqP ⟨DS.src e, hs⟩) (eqP ⟨DS.dst e, hd⟩) ⟨k, hk_lt⟩ := by
      left; constructor
      · change eqP ⟨DS.src ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt), _⟩ = _
        congr 1; exact Subtype.ext (by change DS.src ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = _; rw [hk_eq])
      · change eqP ⟨DS.dst ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt), _⟩ = _
        congr 1; exact Subtype.ext (by change DS.dst ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = _; rw [hk_eq])
    have hw : (outerAtom D cert hmst ctx p hp).graph.w ⟨k, hk_lt⟩ = DS.len e := by
      change DS.len ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = DS.len e
      rw [hk_eq]
    have hle := (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist_le_walk
      (.cons ⟨k, hk_lt⟩ hstep (.nil _))
    simpa [Multigraph.Walk.len, hw] using hle

theorem outerAtom_edges_sum_le :
    (∑ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
      (outerAtom D cert hmst ctx p.1 p.2).graph.m) ≤ (outerStateGraph D cert hmst).M := by
  let DS := outerStateGraph D cert hmst
  have hterm : ∀ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
      (outerAtom D cert hmst ctx p.1 p.2).graph.m =
        ∑ e : Fin DS.M,
          if outerPartOf D cert hmst ctx (DS.src e) = p.1 ∧
             outerPartOf D cert hmst ctx (DS.dst e) = p.1 ∧
             DS.src e ≠ DS.dst e then 1 else 0 := by
    intro p
    change (outerAtomArcList D cert hmst ctx p.1).length = _
    rw [← List.toFinset_card_of_nodup (outerAtomArcList_nodup D cert hmst ctx p.1)]
    rw [show (outerAtomArcList D cert hmst ctx p.1).toFinset =
      Finset.univ.filter (fun e : Fin DS.M =>
        outerPartOf D cert hmst ctx (DS.src e) = p.1 ∧
        outerPartOf D cert hmst ctx (DS.dst e) = p.1 ∧
        DS.src e ≠ DS.dst e) by
      ext e; simp [mem_outerAtomArcList_iff, DS]]
    rw [Finset.card_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _e : Fin DS.M, 1 := by
        apply Finset.sum_le_sum; intro e _
        calc _ ≤ ∑ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
                if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0 := by
              apply Finset.sum_le_sum; intro p _; split_ifs <;> omega
          _ ≤ 1 := by
              by_cases hex : outerIsAtom D cert hmst ctx (outerPartOf D cert hmst ctx (DS.src e)) = true
              · let pe : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true } :=
                  ⟨outerPartOf D cert hmst ctx (DS.src e), hex⟩
                have hsingle : ∀ p : { p // outerIsAtom D cert hmst ctx p = true },
                    (if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0) =
                    (if p = pe then 1 else 0) := fun p => by
                  split_ifs with h1 h2 h2
                  · rfl
                  · exact absurd (Subtype.ext h1.symm) h2
                  · exact absurd (congrArg Subtype.val h2).symm h1
                  · rfl
                simp_rw [hsingle]; simp [Finset.sum_ite_eq']
              · have hzero : ∀ p : { p // outerIsAtom D cert hmst ctx p = true },
                    (if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0) = 0 := fun p => by
                  split_ifs with h1
                  · exfalso; rw [h1] at hex; exact hex p.2
                  · rfl
                simp_rw [hzero]; simp
    _ = DS.M := by simp

end OuterPartAtoms

/-! ## Section 3: Active States and Join-Path Classification -/

section OuterJoinClassify

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (ctx : OuterGridCtx D cert hmst)

/-- Predicate that an augmented outer state `z` is globally active at threshold `W`:
either its attachment `augTheta z < W`, or it belongs to an aligned block `B` with `ctx.blkCutoff B < W`. -/
def IsOuterGlobActive (W : ℝ) (z : AugState D cert hmst) : Prop :=
  augTheta D cert hmst z < (W : WithTop ℝ) ∨
  ∃ oz : StateVertex (outerRadialParams D cert hmst),
    z = .ord oz ∧
    ctx.blkAligned ((outerRadialParams D cert hmst).blockOf oz) ∧
    ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oz) < W

theorem not_outerGlobActive_in_block {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {W : ℝ} {z : StateVertex (outerRadialParams D cert hmst)}
    (hz : (outerRadialParams D cert hmst).blockOf z = B)
    (hW : (ctx.blkAligned B → W ≤ ctx.blkCutoff B) ∧
          (¬ ctx.blkAligned B → ∀ th : ℝ, augTheta D cert hmst (.ord z) = (th : WithTop ℝ) → W ≤ th)) :
    ¬ IsOuterGlobActive D cert hmst ctx W (.ord z) := by
  intro hact
  rcases hact with hth_lt | ⟨oz, heq, hAl, hcut_lt⟩
  · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
    have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
    by_cases hAl : ctx.blkAligned B
    · have hno := outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hz hth.symm
      have := hW.1 hAl; linarith
    · linarith [hW.2 hAl th hth.symm]
  · cases heq; rw [hz] at hAl hcut_lt; linarith [hW.1 hAl]

/-- Key overlap lemma: if ordinary state `z0 ∈ B` (`2 ≤ blockSize P B`) is connected under
`OuterJoinConnected (· < 2 * base k)` to a state `zact` satisfying `IsOuterGlobActive (2 * base k) zact`,
then `ctx.blkCutoff B ≤ base k`, and if `¬ ctx.blkAligned B`, then `ctx.blkHasAtt B` and
`∀ r, ctx.sepUpper B r < base k`. -/
theorem outer_active_overlap_block_bound {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {k : Fin ctx.globGrid.len}
    {z0 : StateVertex (outerRadialParams D cert hmst)}
    {zact : AugState D cert hmst}
    (hz0 : (outerRadialParams D cert hmst).blockOf z0 = B)
    (hconn : OuterJoinConnected D cert hmst (· < 2 * ctx.globGrid.base k) (.ord z0) zact)
    (hact : IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) zact) :
    ctx.blkCutoff B ≤ ctx.globGrid.base k ∧
    (¬ ctx.blkAligned B → ctx.blkHasAtt B ∧ ∀ r, ctx.sepUpper B r < ctx.globGrid.base k) := by
  by_cases hAl : ctx.blkAligned B
  · refine ⟨?_, fun hna => absurd hAl hna⟩
    obtain ⟨kB, hcut_eq, _⟩ := ctx.blkCutoff_aligned B hAl
    rw [hcut_eq]
    by_contra hlt_k; push Not at hlt_k
    have hk_lt : k.val < kB.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [show k = kB from Fin.ext heq.symm] at hlt_k; exact lt_irrefl _ hlt_k
      · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kB]
    have h2k_le : 2 * ctx.globGrid.base k ≤ ctx.blkCutoff B := by
      rw [hcut_eq]; exact ctx.globGrid.base_strictMono hk_lt
    obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
      (fun w hwB th hth hlt => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hwB hth (lt_of_lt_of_le hlt h2k_le))
      hz0 hconn
    exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
      ⟨fun _ => h2k_le, fun hna => absurd hAl hna⟩ hact
  · have hAtt : ctx.blkHasAtt B := by
      by_contra hno
      obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
        (fun w hwB th hth _ => hno ((ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩))
        hz0 hconn
      exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
        ⟨fun h => absurd h hAl, fun _ th hth =>
          absurd ((ctx.blkHasAtt_iff B).mpr ⟨oz, hozB, by rw [hth]; exact WithTop.coe_lt_top _⟩) hno⟩ hact
    obtain ⟨thU, aU, kStar, _, _, hsc_lt, hth_const, _, hsep_eq, hkS1, _, ha_lt⟩ :=
      ctx.unaligned_spec B hns hAl hAtt
    have hkStar_le : kStar.val ≤ k.val := by
      by_contra hgt; push Not at hgt
      have h2k_le := ctx.globGrid.base_strictMono hgt
      obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
        (fun w hwB th hth hlt => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB)); linarith)
        hz0 hconn
      exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
        ⟨fun h => absurd h hAl, fun _ th hth => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const oz hozB)); linarith⟩ hact
    have hbase_le : ctx.globGrid.base kStar ≤ ctx.globGrid.base k := by
      rcases eq_or_lt_of_le hkStar_le with heq | hlt
      · rw [show kStar = k from Fin.ext heq]
      · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kStar]
    have hcut_eq := ctx.blkCutoff_notAligned B hAl
    refine ⟨by linarith, fun _ => ⟨hAtt, fun r => ?_⟩⟩
    rw [hsep_eq r]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le ha_lt hbase_le)

def IsBlockMSTWeight {G : PosGraph} (P : RadialParams G) (B : Fin P.numBlocks) (w : ℝ) : Prop :=
  ∃ e ∈ (blockMST P B).edges, (blockMultigraph P B).w e = w

theorem blockSize_ge_two_of_mem_blockMST {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) (e : Fin (blockMultigraph P B).m) (he : e ∈ (blockMST P B).edges) :
    2 ≤ blockSize P B := by
  have hcard := (blockMST P B).card_edges (blockSize_pos P B)
  have hpos_e : 1 ≤ (blockMST P B).edges.card := Finset.card_pos.mpr ⟨e, he⟩
  change (blockMST P B).edges.card + 1 = blockSize P B at hcard
  omega

theorem outerJoinEdge_inl_inr (leP : ℝ → Prop) (z : AugState D cert hmst) (p : D.A) :
    OuterJoinEdge D cert hmst leP (.inl z) (.inr p) ↔
      D.owner (augPhys D cert hmst z) = p.1 ∧ ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leP th := by
  cases z <;> rfl

theorem isBlockMSTEdge_to_weight {G : PosGraph} (P : RadialParams G)
    {y1 y2 : StateVertex P} {w : ℝ} (hbm : IsBlockMSTEdge P y1 y2 w) :
    P.blockOf y2 = P.blockOf y1 ∧ 0 < w ∧ IsBlockMSTWeight P (P.blockOf y1) w := by
  obtain ⟨B, e, he, hw, hor⟩ := hbm
  have hB1 : P.blockOf y1 = B := by
    rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact (blockStateEquiv P B _).2
  have hB2 : P.blockOf y2 = B := by
    rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> exact (blockStateEquiv P B _).2
  have hwpos : 0 < w := by
    rw [← hw]
    obtain ⟨j, _, hwj⟩ := hasArc_of_isBlockMSTEdge P ⟨B, e, he, rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [← hwj]; exact G.w_pos j
  subst hB1; exact ⟨hB2, hwpos, e, he, hw⟩

set_option maxHeartbeats 800000 in
/-- Classify any `OuterJoinEdge` path starting at `.inl x0` under a downward-closed predicate `leP`
into either an intra-block `blockMST` path (inside one ordinary block) or a global-grid path at
some `k : Fin ctx.globGrid.len` touching an `IsOuterGlobActive` state. -/
theorem outer_join_path_classify {leP : ℝ → Prop}
    (hleP_down : ∀ {a c : ℝ}, a ≤ c → leP c → leP a)
    (x0 : AugState D cert hmst) (v : OuterJoinVertex D cert hmst)
    (hab : Relation.ReflTransGen (OuterJoinEdge D cert hmst leP) (.inl x0) v) :
    (v = .inl x0) ∨
    (∃ (ox oy : StateVertex (outerRadialParams D cert hmst)) (w : ℝ),
      x0 = .ord ox ∧ v = .inl (.ord oy) ∧
      (outerRadialParams D cert hmst).blockOf oy = (outerRadialParams D cert hmst).blockOf ox ∧
      0 < w ∧ leP w ∧
      IsBlockMSTWeight (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf ox) w ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (· ≤ w)) (.inl (.ord ox)) (.inl (.ord oy))) ∨
    (∃ (k : Fin ctx.globGrid.len),
      leP (ctx.globGrid.base k) ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k)) (.inl x0) v ∧
      (∃ z : AugState D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k)) (.inl x0) (.inl z) ∧
        IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) z)) := by
  let hlift := fun {P1 P2 : ℝ → Prop} (h12 : ∀ a, P1 a → P2 a) {a c : OuterJoinVertex D cert hmst}
    (h : Relation.ReflTransGen (OuterJoinEdge D cert hmst P1) a c) =>
      outerJoinConnected_mono D cert hmst h12 h
  have hact_mono : ∀ {W1 W2 : ℝ} {z : AugState D cert hmst}, W1 ≤ W2 →
      IsOuterGlobActive D cert hmst ctx W1 z → IsOuterGlobActive D cert hmst ctx W2 z := by
    intro W1 W2 z h12 h
    rcases h with h1 | ⟨oz, rfl, h1, h2⟩
    · exact Or.inl (lt_of_lt_of_le h1 (WithTop.coe_le_coe.mpr h12))
    · exact Or.inr ⟨oz, rfl, h1, lt_of_lt_of_le h2 h12⟩
  induction hab with
  | refl => exact Or.inl rfl
  | @tail c d _ hcd ih =>
    rcases ih with rfl | ⟨ox, oy, w1, rfl, rfl, hyB, hw1_pos, hw1_le, hbm1, hpath1⟩ | ⟨k1, hk1_le, hpath1, z1, hz1_path, hz1_act⟩
    · cases d with
      | inl y' =>
        cases x0 with
        | treeIn _ => cases y' <;> simp [OuterJoinEdge] at hcd
        | treeOut _ => cases y' <;> simp [OuterJoinEdge] at hcd
        | ord ox =>
          cases y' with
          | treeIn _ => simp [OuterJoinEdge] at hcd
          | treeOut _ => simp [OuterJoinEdge] at hcd
          | ord oy =>
            obtain ⟨w2, hbm, hw2_le⟩ := hcd
            obtain ⟨hyB, hw2_pos, hbm2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
            exact Or.inr (Or.inl ⟨ox, oy, w2, rfl, rfl, hyB, hw2_pos, hw2_le, hbm2,
              Relation.ReflTransGen.single ⟨w2, hbm, le_refl w2⟩⟩)
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := (outerJoinEdge_inl_inr D cert hmst leP x0 p).mp hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta x0 hth
        exact Or.inr (Or.inr ⟨k, hleP_down hk1 hth_le,
          Relation.ReflTransGen.single ((outerJoinEdge_inl_inr D cert hmst _ x0 p).mpr ⟨hown, th, hth, hk2⟩),
          x0, .refl, Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩)
    · cases d with
      | inl y' =>
        cases y' with
        | treeIn _ => simp [OuterJoinEdge] at hcd
        | treeOut _ => simp [OuterJoinEdge] at hcd
        | ord oy' =>
          obtain ⟨w2, hbm, hw2_le⟩ := hcd
          obtain ⟨hy'B, hw2_pos, hbm2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
          rw [hyB] at hy'B hbm2
          rcases le_total w1 w2 with h12 | h12
          · exact Or.inr (Or.inl ⟨ox, oy', w2, rfl, rfl, hy'B, hw2_pos, hw2_le, hbm2,
              Relation.ReflTransGen.tail (hlift (fun a ha => ha.trans h12) hpath1) ⟨w2, hbm, le_refl w2⟩⟩)
          · exact Or.inr (Or.inl ⟨ox, oy', w1, rfl, rfl, hy'B, hw1_pos, hw1_le, hbm1,
              Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, h12⟩⟩)
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta (.ord oy) hth
        by_cases hw1_lt : w1 < 2 * ctx.globGrid.base k
        · exact Or.inr (Or.inr ⟨k, hleP_down hk1 hth_le,
            Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1) ⟨hown, th, hth, hk2⟩,
            .ord oy, hlift (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩)
        · push Not at hw1_lt
          obtain ⟨e1, he1, hwe1⟩ := hbm1
          have hns0 := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) _ e1 he1
          have hAtt0 : ctx.blkHasAtt ((outerRadialParams D cert hmst).blockOf ox) :=
            (ctx.blkHasAtt_iff _).mpr ⟨oy, hyB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          have hAl0 : ctx.blkAligned ((outerRadialParams D cert hmst).blockOf ox) := by
            by_contra hna
            obtain ⟨thU, aU, _, _, ha_le, _, hth_const, hedge_lt, _, _, _, _⟩ :=
              ctx.unaligned_spec ((outerRadialParams D cert hmst).blockOf ox) hns0 hna hAtt0
            have := WithTop.coe_injective (hth.symm.trans (hth_const oy hyB))
            have hlt := hedge_lt e1; rw [hwe1] at hlt; linarith
          have hcut_le : ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf ox) ≤ w1 := by
            have hno := outer_no_join_below_cutoff D cert hmst
              (ctx.blkCutoff_le_scale ((outerRadialParams D cert hmst).blockOf ox)) hyB hth
            linarith
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((outerRadialParams D cert hmst).blockOf ox) hAl0 e1 (hwe1.symm ▸ hcut_le)
          rw [hwe1] at hk2_1 hk2_2
          have hth_lt2 : th < 2 * ctx.globGrid.base k2 := lt_of_lt_of_le hk2 (hw1_lt.trans (le_of_lt hk2_2))
          exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hw1_le,
            Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1) ⟨hown, th, hth, hth_lt2⟩,
            .ord oy, hlift (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hth_lt2)⟩)
    · cases c with
      | inl zc =>
        cases d with
        | inl zd =>
          cases zc with
          | treeIn _ => cases zd <;> simp [OuterJoinEdge] at hcd
          | treeOut _ => cases zd <;> simp [OuterJoinEdge] at hcd
          | ord oy =>
            cases zd with
            | treeIn _ => simp [OuterJoinEdge] at hcd
            | treeOut _ => simp [OuterJoinEdge] at hcd
            | ord oy' =>
              obtain ⟨w2, hbm, hw2_le⟩ := hcd
              by_cases hw2_lt : w2 < 2 * ctx.globGrid.base k1
              · exact Or.inr (Or.inr ⟨k1, hk1_le, Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, hw2_lt⟩, z1, hz1_path, hz1_act⟩)
              · push Not at hw2_lt
                obtain ⟨_, _, e2, he2, hwe2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
                have hnsy := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) _ e2 he2
                have hsymm_k1 : ∀ {u v : OuterJoinVertex D cert hmst},
                    Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k1)) u v →
                    Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k1)) v u := by
                  intro u v h; induction h with
                  | refl => exact .refl
                  | tail _ hst ihs => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hst) ihs
                have hy_z1 : OuterJoinConnected D cert hmst (· < 2 * ctx.globGrid.base k1) (.ord oy) z1 :=
                  Relation.ReflTransGen.trans (hsymm_k1 hpath1) hz1_path
                have ⟨hcut_le_k1, hna_spec⟩ :=
                  outer_active_overlap_block_bound D cert hmst ctx hnsy rfl hy_z1 hz1_act
                have hAl_y : ctx.blkAligned ((outerRadialParams D cert hmst).blockOf oy) := by
                  by_contra hna
                  obtain ⟨hAtt, hsep_lt⟩ := hna_spec hna
                  obtain ⟨_, aU, _, _, _, _, _, hedge_lt, hsep_eq, _, _, _⟩ :=
                    ctx.unaligned_spec ((outerRadialParams D cert hmst).blockOf oy) hnsy hna hAtt
                  have hlt := hwe2 ▸ hedge_lt e2
                  have hw_ls := hwe2 ▸ ctx.localSteps_cov ((outerRadialParams D cert hmst).blockOf oy) hnsy e2
                  have hsep_ls := hsep_lt ctx.localSteps
                  have hle_min : w2 < min ((2 : ℝ) ^ (ctx.localSteps + 1) * ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oy)) (aU / 2) := by
                    refine lt_min ?_ hlt
                    have hcut_pos := ctx.blkCutoff_pos ((outerRadialParams D cert hmst).blockOf oy) hnsy
                    have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ (ctx.localSteps + 1) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
                    nlinarith
                  rw [← hsep_eq ctx.localSteps] at hle_min
                  linarith [ctx.globGrid.base_pos k1]
                have hcut_le_w2 : ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oy) ≤ w2 := by linarith [ctx.globGrid.base_pos k1]
                obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((outerRadialParams D cert hmst).blockOf oy) hAl_y e2 (hwe2.symm ▸ hcut_le_w2)
                rw [hwe2] at hk2_1 hk2_2
                have h12 : 2 * ctx.globGrid.base k1 ≤ 2 * ctx.globGrid.base k2 := by linarith
                exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hw2_le,
                  Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha h12) hpath1) ⟨w2, hbm, hk2_2⟩,
                  z1, hlift (fun a ha => lt_of_lt_of_le ha h12) hz1_path, hact_mono h12 hz1_act⟩)
        | inr p =>
          obtain ⟨hown, th, hth, hth_le⟩ := (outerJoinEdge_inl_inr D cert hmst leP zc p).mp hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta zc hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1)
                ((outerJoinEdge_inl_inr D cert hmst _ zc p).mpr ⟨hown, th, hth, hk2_2⟩),
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1
                ((outerJoinEdge_inl_inr D cert hmst _ zc p).mpr ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩),
              z1, hz1_path, hz1_act⟩)
      | inr p =>
        cases d with
        | inl zd =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta zd hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩)
        | inr q =>
          obtain ⟨e, he_cut, hwe_le, hor⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_corridor e he_cut
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hwe_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨e, he_cut, hk2_2, hor⟩,
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨e, he_cut, lt_of_lt_of_le hk2_2 (by linarith), hor⟩,
              z1, hz1_path, hz1_act⟩)

/-- Inside any part `p`, all states are `StateDirSCC` under `zeroedOuterLen < W` for every `W > 0`! -/
theorem sameOuterPart_implies_zeroed_scc {W : ℝ} (hW : 0 < W)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (hsp : SameOuterPart D cert hmst ctx u v) :
    StateDirSCC (outerStateGraph D cert hmst) (fun i => zeroedOuterLen D cert hmst ctx i < W) u v := by
  let DS := outerStateGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  rcases hsp with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩
  · exact stateDirSCC_refl DS _ u
  · have hcut_pos : 0 < ctx.blkCutoff B := ctx.blkCutoff_pos B hns
    -- Induct on `hconn` to get a walk of `< ctx.blkCutoff B` intrastate edges inside the SAME part!
    have hdir : ∀ {a c : Fin DS.N} {oa oc : StateVertex (outerRadialParams D cert hmst)},
        eqv.symm a = .ord oa → eqv.symm c = .ord oc →
        (outerRadialParams D cert hmst).blockOf oa = B →
        OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord oa) (.ord oc) →
        StateDirReach DS (fun i => zeroedOuterLen D cert hmst ctx i < W) a c := by
      intro a c oa oc ha hc haB hco
      have hgen : ∀ v : OuterJoinVertex D cert hmst,
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord oa)) v →
          ∃ ov : StateVertex (outerRadialParams D cert hmst),
            v = .inl (.ord ov) ∧ (outerRadialParams D cert hmst).blockOf ov = B ∧
            StateDirReach DS (fun i => zeroedOuterLen D cert hmst ctx i < W) a (eqv (.ord ov)) := by
        intro v hv
        induction hv with
        | refl =>
          have haeq : eqv (.ord oa) = a := by rw [← ha]; exact eqv.apply_symm_apply a
          exact ⟨oa, rfl, haB, by rw [haeq]; exact stateDirReach_refl DS _ a⟩
        | @tail x1 x2 hpre hstep ih =>
          obtain ⟨o1, rfl, ho1B, hr1⟩ := ih
          cases x2 with
          | inr p =>
            obtain ⟨_, th, hth, hlt⟩ := hstep
            exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) ho1B hth)
          | inl z2 =>
            cases z2 with
            | treeIn _ => simp [OuterJoinEdge] at hstep
            | treeOut _ => simp [OuterJoinEdge] at hstep
            | ord o2 =>
              obtain ⟨w, hbm, hw_lt⟩ := hstep
              obtain ⟨j, harc_j, _⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
              have ho2B : (outerRadialParams D cert hmst).blockOf o2 = B :=
                (((outerRadialParams D cert hmst).blockOf_eq_iff o1 o2).mpr
                  (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans ho1B
              have haug : AugHasArc D cert hmst (.ord o1) (.ord o2) (.ord (.intrastate j)) :=
                ⟨o1, o2, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord o1, AugState.ord o2, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = eqv (.ord o1) := by
                change eqv ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _; rw [hidx_eq]
              have he_dst : DS.dst e_ds = eqv (.ord o2) := by
                change eqv ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _; rw [hidx_eq]
              have hsp12 : SameOuterPart D cert hmst ctx (DS.src e_ds) (DS.dst e_ds) := by
                rw [he_src, he_dst]
                exact Or.inr ⟨B, o1, o2, hns, by rw [Equiv.symm_apply_apply], by rw [Equiv.symm_apply_apply],
                  ho1B, ho2B, Relation.ReflTransGen.single ⟨w, hbm, hw_lt⟩⟩
              have hz_lt : zeroedOuterLen D cert hmst ctx e_ds < W := by
                unfold zeroedOuterLen; rw [if_pos hsp12]; exact hW
              exact ⟨o2, rfl, ho2B, stateDirReach_trans hr1 ⟨.cons e_ds he_src he_dst (.nil _), hz_lt, trivial⟩⟩
      obtain ⟨ov, hov, _, hr⟩ := hgen (.inl (.ord oc)) hco
      cases hov
      have hceq : eqv (.ord oc) = c := by rw [← hc]; exact eqv.apply_symm_apply c
      rwa [hceq] at hr
    have hsymm : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord oy) (.ord ox) := by
      have hgen : ∀ a c : OuterJoinVertex D cert hmst,
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) a c →
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) c a := fun a c h => by
        induction h with
        | refl => exact .refl
        | tail _ hst ih => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hst) ih
      exact hgen _ _ hconn
    exact ⟨hdir hux hvy hxB hconn, hdir hvy hux hyB hsymm⟩

/-- Exact characterization of `StateDirSCC` under `zeroedOuterLen < W` (`W > 0`):
equivalent to `SameOuterPart ctx u v ∨ OuterJoinConnected (· < W) (eqv.symm u) (eqv.symm v)`! -/
theorem zeroed_scc_iff_part_or_join {W : ℝ} (hW : 0 < W)
    (u v : Fin (outerStateGraph D cert hmst).N) :
    StateDirSCC (outerStateGraph D cert hmst) (fun i => zeroedOuterLen D cert hmst ctx i < W) u v ↔
    SameOuterPart D cert hmst ctx u v ∨
      OuterJoinConnected D cert hmst (· < W)
        ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  by_cases hsp : SameOuterPart D cert hmst ctx u v
  · exact ⟨fun _ => Or.inl hsp, fun _ => sameOuterPart_implies_zeroed_scc D cert hmst ctx hW hsp⟩
  · rw [zeroed_outer_scc_iff_orig D cert hmst ctx hW hsp,
      outerStateGraph_scc_iff_join D cert hmst hW (fun h1 h2 => lt_of_le_of_lt h1 h2)]
    simp [hsp]

end OuterJoinClassify

end SSSP.Outer
