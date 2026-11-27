import SSSP.Evaluation.ProtectedContracts
import SSSP.Evaluation.RunSkip
import SSSP.Evaluation.DoneProtected
import SSSP.Evaluation.ProtectedCrossing
import SSSP.Evaluation.ProtectedAvailabilityPreservation
import SSSP.Evaluation.ScanZipper

/-!
# Structural, Alignment, Clean-Before, and Amortized Cost Theorem for `scanZipper`
-/

set_option autoImplicit false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

set_option maxHeartbeats 800000 in
/-- Helper: `scanZipper` preserves `StructInv`, `GhostInv`, `PiecesValid`, `ZipperGhost`,
`CleanBefore`, `ExtDecrease`, and satisfies the exact amortized potential inequality! -/
theorem scanZipper_struct_cost_protected {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D)
    (aux : EvalAux ONH) (env : ClipEnv ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (hXI : ONH.isInternal X = true)
    (hvc : VisitChildSpec ONH env X visitChild)
    (hvcf : VisitChildFeasSpec ONH H.sources env X visitChild)
    (hvcp : VisitChildProtectedSpec ONH H env X visitChild)
    (slotLo b u' v' : ℝ) (cap' : WithTop ℝ) (cl : Bool)
    (hb_eq : b = slotLo + ONH.nu X) (hsu : slotLo ≤ u') (huv : u' < v') (hvb : v' ≤ b)
    (hw_child : ValidWindow env v' cap' (some b)) :
    ∀ (fuel : ℕ) (doneRev todo : List (EvalPiece ONH.K))
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      zipperMeasure todo < fuel →
      StructInv ONH cuts st onStack →
      GhostInv ONH st ghost onStack →
      (∀ A, ONH.forest.IsAncestor A X → onStack A) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (∀ q ∈ todo, ∀ w cPt, pieceAnc ONH X q w →
        ghost.clipPt w = some cPt → ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      (∀ w cPt, ONH.forest.IsAncestor X w → w ≠ X → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v' = hi ∧ cPt = hi)) →
      (st.status X ≠ .unopened ∧ st.status X ≠ .retired) →
      CleanBefore st X u' →
      PiecesValid ONH X cuts st (doneRev.reverse ++ todo) →
      ZipperGhost ONH X slotLo b u' v' cap' st ghost doneRev todo →
      FeasInv ONH H.sources st →
      ProtectedLifecycle H ONH st →
      ProtectedBefore H ONH st X u' →
      (∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) < (v' : WithTop ℝ) → st.emitted y = ⊤ → Nonempty (AvailableSuffix H st X y)) →
      (∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) ≤ cap') →
      ProtectedDone H ONH st X v' doneRev →
      let res := (scanZipper aux visitChild X b u' v' cap' fuel doneRev todo st).val
      ∃ (cuts' : Finset ℕ) (ghost' : GhostState ONH),
        FeasInv ONH H.sources res.2 ∧
        ProtectedLifecycle H ONH res.2 ∧
        ProtectedBefore H ONH res.2 X v' ∧
        StructInv ONH cuts' res.2 onStack ∧
        GhostInv ONH res.2 ghost' onStack ∧
        cuts ⊆ cuts' ∧
        (∀ k ∈ cuts', k ∈ cuts ∨ (ONH.leafLo X < k ∧ k < ONH.leafHi X)) ∧
        (∀ w, ¬ ONH.forest.IsAncestor X w ∨ w = X →
          res.2.status w = st.status w ∧ ghost'.clipPt w = ghost.clipPt w ∧
          ghost'.regd w = ghost.regd w ∧ (w ≠ X → ghost'.unregBound w = ghost.unregBound w)) ∧
        (∀ w cPt, ONH.forest.IsAncestor X w → w ≠ X → ghost'.clipPt w = some cPt →
          ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v' = hi ∧ cPt = hi)) ∧
        (∀ y, ¬ ONH.forest.IsAncestor X (ONH.leaf y) → res.2.emitted y = st.emitted y) ∧
        (∀ y, res.2.tent y ≤ st.tent y) ∧
        (∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → res.2.emitted y = (d : WithTop ℝ)) ∧
        (∀ w, st.status w = .retired → res.2.status w = .retired) ∧
        (∀ w, st.status w ≠ .unopened → res.2.status w ≠ .unopened) ∧
        (∀ y (t : ℝ), (t : WithTop ℝ) ≤ st.tent y → t ≤ u' → (t : WithTop ℝ) ≤ res.2.tent y) ∧
        ExtDecrease ONH X u' st res.2 ∧
        PiecesValid ONH X cuts' res.2 res.1 ∧
        PiecesGhostValid ONH X slotLo res.2 ghost' res.1 ∧
        (∀ c, .reg c ∈ res.1 → ∀ sl ex ps, res.2.status c = .live sl ex ps →
          ParentAlign ONH c sl ex (some b) ∧ (ghost'.clipPt c).getD sl = v' ∧ (v' : WithTop ℝ) ≤ cap' ∧ sl ≤ v' ∧ v' < sl + ONH.nu c ∧ v' ≤ ex) ∧
        (∀ x, ActiveUnder res.2 X x → (v' : WithTop ℝ) ≤ res.2.tent x ∨ cap' < res.2.tent x) ∧
        ((scanZipper aux visitChild X b u' v' cap' fuel doneRev todo st).cost : ℝ) +
          evalPot ONH res.2 ghost' onStack +
          (res.1.map (piecePotAfter ONH res.2 ghost' X slotLo cl)).sum ≤
        evalPot ONH st ghost onStack +
          (doneRev.map (piecePotAfter ONH st ghost X slotLo cl)).sum +
          (todo.map (piecePotBefore ONH st ghost X slotLo cl)).sum := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro doneRev todo cuts st ghost onStack _ hmeas hinv hg hstack hstack_strict hclip_todo hclip_all hX_not hclean hpv hzg hf hlife hbefore havail hcap hdone
    have hnuX : 0 < ONH.nu X := ONH.nu_pos X hXI
    have hC0_pos : (0 : ℝ) < evalC0 := by have := evalC0_ge; linarith
    have hrun_in_X : ∀ lo hi, lo ≤ hi → hi < (ONH.childOrder X).length →
        ONH.leafLo X ≤ runLeafLo ONH X lo ∧ runLeafHi ONH X hi ≤ ONH.leafHi X := by
      intro lo hi hlo hhi
      have hlo_lt : lo < (ONH.childOrder X).length := by omega
      have h1 := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem X _).mp (List.getElem_mem hlo_lt)))
      have h2 := leafInterval_subset_of_anc ONH (ONH.forest.isAncestor_parent ((ONH.childOrder_mem X _).mp (List.getElem_mem hhi)))
      exact ⟨by simpa [runLeafLo, hlo_lt] using h1.1, by simpa [runLeafHi, hhi] using h2.2⟩
    -- Helper: child index `k1 < k2` implies `leafHi c1 ≤ leafLo c2`!
    have hidx_lt_leaf : ∀ k1 k2 (h1 : k1 < (ONH.childOrder X).length) (h2 : k2 < (ONH.childOrder X).length),
        k1 < k2 → ONH.leafHi ((ONH.childOrder X)[k1]'h1) ≤ ONH.leafLo ((ONH.childOrder X)[k2]'h2) := by
      intro k1 k2 h1 h2 hlt
      have hcc := ONH.leafInterval_children X hXI (by omega)
      by_cases heq : k1 + 1 = k2
      · subst heq; exact le_of_eq (hcc.2.2 k1 h2)
      · have hr := (runLeaf_spec ONH hXI (show k1 + 1 ≤ k2 - 1 by omega) (by omega)).1
        have hm1 : ONH.leafHi ((ONH.childOrder X)[k1]'h1) = runLeafLo ONH X (k1 + 1) := by
          simp only [runLeafLo, show k1 + 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
          exact hcc.2.2 k1 (by omega)
        have hm2 : runLeafHi ONH X (k2 - 1) = ONH.leafLo ((ONH.childOrder X)[k2]'h2) := by
          simp only [runLeafHi, show k2 - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
          have h := hcc.2.2 (k2 - 1) (by omega)
          have hkeq : k2 - 1 + 1 = k2 := by omega
          simpa only [hkeq] using h
        omega
    cases todo with
    | nil =>
      simp only [scanZipper, Comp.pure_val, Comp.pure_cost, List.append_nil] at hpv ⊢
      have hprogress_nil := protectedBefore_of_done_all H st hXI v' cuts doneRev hpv hlife hdone
      refine ⟨cuts, ghost, hf, hlife, hprogress_nil, hinv, hg, Finset.Subset.refl _, fun _ h => Or.inl h,
        fun _ _ => ⟨trivial, rfl, rfl, fun _ => rfl⟩, hclip_all, fun _ _ => trivial, fun _ => le_refl _,
        fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ h _ => h, extDecrease_refl ONH X u' st,
        hpv, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun c hc => hzg.done_ghost.1 c (List.mem_reverse.mp hc),
          fun lo hi hm => hzg.done_ghost.2 lo hi (List.mem_reverse.mp hm)⟩
      · intro c hc; exact hzg.done_align c (List.mem_reverse.mp hc)
      · intro x ⟨hax, hact⟩
        have hne : ONH.leaf x ≠ X := fun h => by
          have := isInternal_leaf_false ONH x; rw [h, hXI] at this; cases this
        have hlt_d : ONH.forest.depth X < ONH.forest.depth (ONH.leaf x) := by
          rcases lt_or_eq_of_le hax.1 with h | h
          · exact h
          · exfalso; apply hne; have := hax.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
        set cx := ONH.forest.ancestorAt (ONH.leaf x) (ONH.forest.depth X + 1)
        have hdcx : ONH.forest.depth cx = ONH.forest.depth X + 1 :=
          ONH.forest.depth_ancestorAt (by omega : ONH.forest.depth X + 1 ≤ ONH.forest.depth (ONH.leaf x))
        have hacx : ONH.forest.IsAncestor cx (ONH.leaf x) :=
          ONH.forest.isAncestor_ancestorAt (by omega : ONH.forest.depth X + 1 ≤ ONH.forest.depth (ONH.leaf x))
        have hpcx : ONH.forest.parent cx = some X := by
          cases hp : ONH.forest.parent cx with
          | none => have := ONH.forest.depth_root cx hp; omega
          | some p =>
            have hdp := ONH.forest.depth_parent cx p hp
            have hpeq : p = X := ONH.forest.isAncestor_of_eq_depth
              (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hp) hacx) hax (by omega)
            exact congrArg some hpeq
        have hX_anc_cx : ONH.forest.IsAncestor X cx := ONH.forest.isAncestor_parent hpcx
        have hcx_not_ret : st.status cx ≠ .retired := hact cx hX_anc_cx hacx
        rcases hpv.cover cx hpcx with hret | hreg | ⟨lo, hi, hunr, hlo_le, hle_hi⟩
        · exact absurd hret hcx_not_ret
        · exact hzg.done_clean (.reg cx) (List.mem_reverse.mp hreg) x
            ⟨hacx, fun w hw1 hw2 => hact w (ONH.forest.isAncestor_trans hX_anc_cx hw1) hw2⟩
        · have hwf_u := hpv.wf (.unreg lo hi) hunr
          have hmem_cx : cx ∈ ONH.childOrder X := (ONH.childOrder_mem X cx).mpr hpcx
          have hidx_lt : (ONH.childOrder X).idxOf cx < (ONH.childOrder X).length :=
            List.idxOf_lt_length_iff.mpr hmem_cx
          have hget : (ONH.childOrder X)[(ONH.childOrder X).idxOf cx]'hidx_lt = cx :=
            List.getElem_idxOf hidx_lt
          have hx_in := ((runLeaf_spec ONH hXI hwf_u.1 hwf_u.2).2.2 x).mpr
            ⟨(ONH.childOrder X).idxOf cx, hidx_lt, hlo_le, hle_hi, hget.symm ▸ hacx⟩
          exact hzg.done_clean (.unreg lo hi) (List.mem_reverse.mp hunr) x hx_in.1 hx_in.2
      · rw [List.map_reverse, List.sum_reverse]
        simp only [List.map_nil, List.sum_nil, add_zero, Nat.cast_zero, zero_add, le_refl]
    | cons p rest =>
      cases p with
      | unreg lo hi =>
        have hmem_p : EvalPiece.unreg lo hi ∈ doneRev.reverse ++ (.unreg lo hi :: rest) := by simp
        have hwf_p := hpv.wf (.unreg lo hi) hmem_p
        have hex_p := hpv.unreg_exact lo hi hmem_p
        have hq := queryRunMin_spec aux hXI hinv hwf_p.1 hwf_p.2 hex_p.1
        set ke := rangeMin (fun p => st.tent (ONH.posLeaf p))
          (runLeafLo ONH X lo) (runLeafHi ONH X hi) hex_p.1.1 hex_p.1.2.1
        have hcd := checkDue_spec u' v' cap' ke.key
        have hke_spec := rangeMin_key_spec (fun p => st.tent (ONH.posLeaf p))
          hex_p.1.1 hex_p.1.2.1
        have hzg_u := hzg.todo_unreg lo hi (List.mem_cons_self ..)
        -- Every leaf `x` in `[lo..hi)` is `ActiveUnder st X x`, hence `u' ≤ st.tent x`!
        have hrun_act : ∀ x : Fin D.N,
            runLeafLo ONH X lo ≤ (ONH.leafPos x).val → (ONH.leafPos x).val < runLeafHi ONH X hi →
            ActiveUnder st X x := by
          intro x hx1 hx2
          obtain ⟨t, ht, ht1, ht2, hanc_t⟩ := ((runLeaf_spec ONH hXI hwf_p.1 hwf_p.2).2.2 x).mp ⟨hx1, hx2⟩
          have hpt : ONH.forest.parent ((ONH.childOrder X)[t]'ht) = some X :=
            (ONH.childOrder_mem X _).mp (List.getElem_mem ht)
          refine ⟨ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpt) hanc_t, ?_⟩
          intro w hw1 hw2
          by_cases hwX : w = X
          · subst hwX; exact hX_not.2
          · have hlt_d : ONH.forest.depth X < ONH.forest.depth w := by
              rcases lt_or_eq_of_le hw1.1 with h | h
              · exact h
              · exfalso; apply hwX; have := hw1.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
            have hdt := ONH.forest.depth_parent _ X hpt
            have hanc_ct_w : ONH.forest.IsAncestor ((ONH.childOrder X)[t]'ht) w := by
              have hdep : ONH.forest.depth ((ONH.childOrder X)[t]'ht) ≤ ONH.forest.depth w := by omega
              have ha1 := ONH.forest.isAncestor_ancestorAt hdep
              have hd1 := ONH.forest.depth_ancestorAt hdep
              have heq := ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_trans ha1 hw2) hanc_t hd1
              rwa [heq] at ha1
            have hun := hinv.unopened_desc _ w (hex_p.2 t ht ht1 ht2) hanc_ct_w
            rw [hun]; intro hc; cases hc
        simp only [scanZipper, Comp.bind_val', Comp.bind_cost', hq.1]
        cases hoz : (checkDue u' v' cap' ke.key).val with
        | none =>
          -- No split! Move `.unreg lo hi` from `todo` to `doneRev`.
          have hrun_clean : ∀ x : Fin D.N,
              runLeafLo ONH X lo ≤ (ONH.leafPos x).val → (ONH.leafPos x).val < runLeafHi ONH X hi →
              (v' : WithTop ℝ) ≤ st.tent x ∨ cap' < st.tent x := by
            -- `ke.key` is `st.tent (posLeaf ke.idx) ≥ u'`, and `checkDue = none` implies `v' ≤ ke.key ∨ cap' < ke.key`!
            have hx_ke := hke_spec.2.1
            have hpx_ke : (ONH.leafPos (ONH.posLeaf ke.idx)).val = ke.idx.val :=
              congrArg Fin.val (ONH.leafPos_posLeaf ke.idx)
            have hke_ge_u : (u' : WithTop ℝ) ≤ ke.key := by
              rw [hke_spec.2.2]
              exact hclean (ONH.posLeaf ke.idx) (hrun_act _ (hpx_ke ▸ hx_ke.1) (hpx_ke ▸ hx_ke.2))
            have hke_big : (v' : WithTop ℝ) ≤ ke.key ∨ cap' < ke.key := by
              cases hkey : ke.key with
              | top => exact Or.inl le_top
              | coe z =>
                have huz : u' ≤ z := WithTop.coe_le_coe.mp (hkey ▸ hke_ge_u)
                have hnot : ¬ (u' ≤ z ∧ z < v' ∧ (z : WithTop ℝ) ≤ cap') := by
                  rintro ⟨h1, h2, h3⟩
                  have hsome := (hcd.1 z).mpr ⟨hkey, h1, h2, h3⟩
                  rw [hoz] at hsome; cases hsome
                by_cases hzv : z < v'
                · right; by_contra hle; push Not at hle; exact hnot ⟨huz, hzv, hle⟩
                · left; exact WithTop.coe_le_coe.mpr (not_lt.mp hzv)
            intro x hx1 hx2
            have hle_x : ke.key ≤ st.tent x := by
              have hle := hke_spec.1 (ONH.leafPos x) hx1 hx2
              rwa [ONH.posLeaf_leafPos] at hle
            rcases hke_big with h1 | h2
            · exact Or.inl (h1.trans hle_x)
            · exact Or.inr (lt_of_lt_of_le h2 hle_x)
          have hpv' : PiecesValid ONH X cuts st ((.unreg lo hi :: doneRev).reverse ++ rest) := by
            simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hpv
          have hzg' : ZipperGhost ONH X slotLo b u' v' cap' st ghost (.unreg lo hi :: doneRev) rest :=
            { done_ghost := ⟨fun c hc => hzg.done_ghost.1 c (by simpa using hc), fun l r hm => by
                rcases List.mem_cons.mp hm with heq | htl
                · cases heq; exact hzg_u
                · exact hzg.done_ghost.2 l r htl⟩
              done_align := fun c hc => hzg.done_align c (by simpa using hc)
              done_clean := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | htl
                · exact hrun_clean
                · exact hzg.done_clean q htl
              todo_reg := fun c hc => hzg.todo_reg c (List.mem_cons_of_mem _ hc)
              todo_unreg := fun l r hm => hzg.todo_unreg l r (List.mem_cons_of_mem _ hm) }
          have hmeas' : zipperMeasure rest < fuel := by
            simp only [zipperMeasure] at hmeas; omega
          have hearlier_run : ∀ d, ONH.forest.parent d = some X →
              (ONH.childOrder X).idxOf d < lo → ProtectedBefore H ONH st d v' :=
            protectedBefore_earlier_child H st X v' cuts doneRev (.unreg lo hi) rest hpv hlife hdone
          have hkey_lower : (u' : WithTop ℝ) ≤ ke.key := by
            rw [hke_spec.2.2]
            have hpx : (ONH.leafPos (ONH.posLeaf ke.idx)).val = ke.idx.val :=
              congrArg Fin.val (ONH.leafPos_posLeaf ke.idx)
            exact hclean (ONH.posLeaf ke.idx)
              (hrun_act _ (hpx ▸ hke_spec.2.1.1) (hpx ▸ hke_spec.2.1.2))
          have hrun_complete := run_protected_complete_of_no_due H st
            ⟨hf.tent_feas, hf.emit_feas⟩ hlife hinv.emit_relaxed hXI lo hi u' v' cap' ke.key
            (by linarith [hb_eq]) hbefore hearlier_run
            (fun y hy hry htop htime => by
              obtain ⟨d, hpd, _, _, hdy⟩ := hry
              exact havail y hy (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpd) hdy) htime htop)
            (fun y hry => by
              obtain ⟨d, hpd, _, _, hdy⟩ := hry
              exact hcap y (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpd) hdy))
            (fun y hry => by
              have hrange := (runBelow_iff_leafPos ONH hXI hwf_p.1 hwf_p.2 y).mp hry
              have hh := hke_spec.1 (ONH.leafPos y) hrange.1 hrange.2
              simpa only [ONH.posLeaf_leafPos] using hh)
            hkey_lower hoz
          have hdone_skip : ProtectedDone H ONH st X v' (.unreg lo hi :: doneRev) := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hrun_complete
            · exact hdone q hq
          obtain ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, h3, h4, h5, h5c, h6, h7, h8, h9, h9b, h10, h11, h12, h13, h14, h15, hpot⟩ :=
            ih (.unreg lo hi :: doneRev) rest cuts st ghost onStack hmeas' hinv hg hstack hstack_strict
              (fun q hq => hclip_todo q (List.mem_cons_of_mem _ hq))
              hclip_all hX_not hclean hpv' hzg' hf hlife hbefore havail hcap hdone_skip
          refine ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, h3, h4, h5, h5c, h6, h7, h8, h9, h9b, h10, h11, h12, h13, h14, h15, ?_⟩
          have hrem_pos : 1 ≤ remVisits slotLo (ghost.unregBound X lo hi) (ONH.nu X) cl :=
            remVisits_pos hzg_u.2.1 cl
          have hdrop : piecePotAfter ONH st ghost X slotLo cl (.unreg lo hi) + evalC0 =
              piecePotBefore ONH st ghost X slotLo cl (.unreg lo hi) := by
            unfold piecePotAfter piecePotBefore
            have hsub : ((remVisits slotLo (ghost.unregBound X lo hi) (ONH.nu X) cl - 1 : ℕ) : ℝ) + 1 =
                (remVisits slotLo (ghost.unregBound X lo hi) (ONH.nu X) cl : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hrem_pos
            nlinarith
          simp only [List.map_cons, List.sum_cons] at hpot ⊢
          have hcq : ((queryRunMin aux X lo st).cost : ℝ) ≤ 5005 := by exact_mod_cast hq.2
          have hcc : ((checkDue u' v' cap' ke.key).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
          have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
          have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
          push_cast; linarith
        | some z =>
          -- SPLIT at `xMin = ONH.posLeaf ke.idx`!
          obtain ⟨hke_z, huz, hzv, hzcap⟩ := (hcd.1 z).mp hoz
          set xMin := ONH.posLeaf ke.idx
          have hpx_min : (ONH.leafPos xMin).val = ke.idx.val := congrArg Fin.val (ONH.leafPos_posLeaf ke.idx)
          have hx_in : runLeafLo ONH X lo ≤ (ONH.leafPos xMin).val ∧
              (ONH.leafPos xMin).val < runLeafHi ONH X hi := by
            rw [hpx_min]; exact hke_spec.2.1
          have hx_tent : st.tent xMin = (z : WithTop ℝ) := by
            rw [← hke_z, hke_spec.2.2]
          obtain ⟨t, ht, cuts1, ht1, ht2, hanc_ci, hcuts1_new, hcuts1_sub,
              hnp_eq, hinv1, hem1, hst1_eq, htent1_le, htent1_out, htent1_ge_b,
              hex_ci, hex_L, hex_R, hsp_cost⟩ :=
            splitRunAt_spec aux hXI (b := b) (z := z) hwf_p.1 hwf_p.2 hx_in hinv hstack hX_not.1 hex_p.1 hex_p.2
          set ci := (ONH.childOrder X)[t]'ht
          set resSp := (splitRunAt aux X b z lo hi xMin st).val
          set newPieces := resSp.1
          set st1 := resSp.2
          have hf1 : FeasInv ONH H.sources st1 := splitRunAt_feas aux hXI hwf_p.1 hwf_p.2 hx_in
            (hx_tent ▸ hf.tent_feas xMin) hf
          have hlife1 : ProtectedLifecycle H ONH st1 :=
            protectedLifecycle_of_same_emitted_status H st st1 hem1 hst1_eq hlife
          have hperm1 : ∀ y (d : ℝ), st.emitted y = (d : WithTop ℝ) → st1.emitted y = (d : WithTop ℝ) := by
            intro y d hy; rw [hem1]; exact hy
          have hbefore1 := protectedBefore_preserved H st st1 hperm1 hbefore
          have hdone1 := protectedDone_preserved H st st1 hperm1 hdone
          have havail1 : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
              targetDist phys H.sources (D.proj y) < (v' : WithTop ℝ) → st1.emitted y = ⊤ → Nonempty (AvailableSuffix H st1 X y) := by
            intro y hy hxy htime htop
            have htop0 : st.emitted y = ⊤ := by rw [← hem1]; exact htop
            obtain ⟨A⟩ := havail y hy hxy htime htop0
            exact availableSuffix_preserved H st st1 ⟨hf1.tent_feas, hf1.emit_feas⟩
              hlife1.emitted_exact hinv1.emit_relaxed htent1_le A htop
          have hp_ci : ONH.forest.parent ci = some X := (ONH.childOrder_mem X ci).mp (List.getElem_mem ht)
          have hidx_ci : (ONH.childOrder X).idxOf ci = t := by
            have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem ht)
            exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (List.getElem_idxOf hlt)
          -- Construct `ghost1`: mark `ci` registered and record supplemental bounds `uL`/`uR`!
          let uL : ℝ := max b (z + ONH.S ci + ONH.gap X (t - 1))
          let uR : ℝ := max b (z + ONH.S ci + ONH.gap X t)
          let ghost1 : GhostState ONH :=
            { clipPt := ghost.clipPt
              regd := Function.update ghost.regd ci true
              unregBound := fun Y l r =>
                if Y = X ∧ l = lo ∧ r = t - 1 ∧ lo < t then uL
                else if Y = X ∧ l = t + 1 ∧ r = hi ∧ t < hi then uR
                else ghost.unregBound Y l r }
          -- Verify `ghost1` agrees with `ghost` on ALL `doneRev` and `rest` pieces (disjoint from `[lo, hi]`)!
          have hpv_ord := hpv.ordered
          have hdone_lt_lo : ∀ q ∈ doneRev, pieceHiIdx ONH X q < lo := by
            intro q hq
            have hpair := (List.pairwise_append.mp hpv_ord).2.2 q (List.mem_reverse.mpr hq)
              (.unreg lo hi) (List.mem_cons_self ..)
            exact hpair
          have hrest_gt_hi : ∀ q ∈ rest, hi < pieceLoIdx ONH X q := by
            intro q hq
            have hpair := (List.pairwise_cons.mp (List.pairwise_append.mp hpv_ord).2.1).1 q hq
            exact hpair
          have hgb_unchanged : ∀ q, (q ∈ doneRev ∨ q ∈ rest) →
              match q with
              | .unreg l r => ghost1.unregBound X l r = ghost.unregBound X l r
              | .reg _ => True := by
            intro q hq
            cases q with
            | reg _ => trivial
            | unreg l r =>
              have hwf_q := hpv.wf (.unreg l r) (by rcases hq with h | h <;> simp [h])
              have hdisj : r < lo ∨ hi < l := by
                rcases hq with h | h
                · exact Or.inl (hdone_lt_lo (.unreg l r) h)
                · exact Or.inr (hrest_gt_hi (.unreg l r) h)
              have h1 : ¬ (l = lo ∧ r = t - 1 ∧ lo < t) := by omega
              have h2 : ¬ (l = t + 1 ∧ r = hi ∧ t < hi) := by omega
              simp only [ghost1, true_and, h1, h2, ↓reduceIte]
          -- Verify `GhostInv ONH st1 ghost1 onStack`!
          have hg1 : GhostInv ONH st1 ghost1 onStack := by
            refine ⟨?_, ?_⟩
            · intro u w hu hpw
              rw [hst1_eq] at hu
              have hw_ne_ci : w ≠ ci := by
                intro h; subst h; rw [hp_ci] at hpw; cases hpw; exact hX_not.1 hu
              show Function.update ghost.regd ci true w = false
              rw [Function.update_of_ne hw_ne_ci]
              exact hg.unop_not_regd u w hu hpw
            · intro Y slY exY psY hnotY hsY
              rw [hst1_eq] at hsY
              have hY_ne_X : Y ≠ X := fun h => hnotY (h ▸ hstack X (ONH.forest.isAncestor_refl X))
              obtain ⟨h1, h1b, h2, h3, h3b, h4⟩ := hg.live_ghost Y slY exY psY hnotY hsY
              refine ⟨h1, h1b, ⟨fun c hc => by rw [hst1_eq]; exact h2.1 c hc, fun l r hm => ?_⟩, h3,
                fun c hc slc exc psc hsc => h3b c hc slc exc psc (by rwa [hst1_eq] at hsc),
                fun P slP expP psP hnotP hp hP => h4 P slP expP psP hnotP hp (by rwa [hst1_eq] at hP)⟩
              obtain ⟨hr1, hr2, x, hx1, hx2, hx3⟩ := h2.2 l r hm
              have hgbY : ghost1.unregBound Y l r = ghost.unregBound Y l r := by
                simp only [ghost1, hY_ne_X, false_and, ↓reduceIte]
              refine ⟨fun k hk hk1 hk2 => ?_, hgbY ▸ hr2, x, hx1, hx2, hgbY ▸ (htent1_le x).trans hx3⟩
              have hne_ci : (ONH.childOrder Y)[k]'hk ≠ ci := by
                intro heq
                have hpY := (ONH.childOrder_mem Y _).mp (List.getElem_mem hk)
                rw [heq, hp_ci] at hpY; exact hY_ne_X (Option.some.inj hpY).symm
              show Function.update ghost.regd ci true _ = false
              rw [Function.update_of_ne hne_ci]
              exact hr1 k hk hk1 hk2
          -- Helper: cuts added by `splitRunAt` lie strictly inside `(runLeafLo X lo, runLeafHi X hi)`,
          -- hence disjoint from every `doneRev` and `rest` piece!
          have hcuts1_disj_other : ∀ q, (q ∈ doneRev ∨ q ∈ rest) →
              match q with
              | .reg c => runLeafHi ONH X hi ≤ ONH.leafLo c ∨ ONH.leafHi c ≤ runLeafLo ONH X lo
              | .unreg l r => runLeafHi ONH X hi ≤ runLeafLo ONH X l ∨ runLeafHi ONH X r ≤ runLeafLo ONH X lo := by
            intro q hq
            have hwf_q := hpv.wf q (by rcases hq with h | h <;> simp [h])
            cases q with
            | reg c =>
              have hmc : c ∈ ONH.childOrder X := (ONH.childOrder_mem X c).mpr hwf_q
              have hic := List.idxOf_lt_length_iff.mpr hmc
              have hgc : (ONH.childOrder X)[(ONH.childOrder X).idxOf c]'hic = c := List.getElem_idxOf hic
              rcases hq with h | h
              · right
                have hlt := hdone_lt_lo (.reg c) h; dsimp only [pieceHiIdx] at hlt
                have hle := hidx_lt_leaf _ lo hic (by omega) hlt
                simpa [hgc, runLeafLo, show lo < (ONH.childOrder X).length by omega] using hle
              · left
                have hlt := hrest_gt_hi (.reg c) h; dsimp only [pieceLoIdx] at hlt
                have hle := hidx_lt_leaf hi _ hwf_p.2 hic hlt
                simpa [hgc, runLeafHi, hwf_p.2] using hle
            | unreg l r =>
              rcases hq with h | h
              · right
                have hlt := hdone_lt_lo (.unreg l r) h; dsimp only [pieceHiIdx] at hlt
                have hle := hidx_lt_leaf r lo hwf_q.2 (by omega) hlt
                simpa [runLeafHi, runLeafLo, hwf_q.2, show lo < (ONH.childOrder X).length by omega] using hle
              · left
                have hlt := hrest_gt_hi (.unreg l r) h; dsimp only [pieceLoIdx] at hlt
                have hle := hidx_lt_leaf hi l hwf_p.2 (by omega) hlt
                simpa [runLeafHi, runLeafLo, hwf_p.2, show l < (ONH.childOrder X).length by omega] using hle
          -- Verify `PiecesValid ONH X cuts1 st1 (doneRev.reverse ++ (newPieces ++ rest))`!
          have hpv1 : PiecesValid ONH X cuts1 st1 (doneRev.reverse ++ (newPieces ++ rest)) := by
            have hnp_wf : ∀ q ∈ newPieces, match q with
                | .reg c => ONH.forest.parent c = some X
                | .unreg l r => l ≤ r ∧ r < (ONH.childOrder X).length := by
              intro q hq; rw [hnp_eq] at hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with (hL | rfl) | hR
              · split_ifs at hL with hlt1
                · simp only [List.mem_singleton] at hL; subst hL; exact ⟨by omega, by omega⟩
                · cases hL
              · exact hp_ci
              · split_ifs at hR with hlt2
                · simp only [List.mem_singleton] at hR; subst hR; exact ⟨by omega, by omega⟩
                · cases hR
            have hnp_bounds : ∀ q ∈ newPieces, lo ≤ pieceLoIdx ONH X q ∧ pieceHiIdx ONH X q ≤ hi := by
              intro q hq; rw [hnp_eq] at hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with (hL | rfl) | hR
              · split_ifs at hL with hlt1
                · simp only [List.mem_singleton] at hL; subst hL; simp [pieceLoIdx, pieceHiIdx]; omega
                · cases hL
              · simp [pieceLoIdx, pieceHiIdx, hidx_ci]; omega
              · split_ifs at hR with hlt2
                · simp only [List.mem_singleton] at hR; subst hR; simp [pieceLoIdx, pieceHiIdx]; omega
                · cases hR
            have hnp_ord : newPieces.Pairwise (fun p1 p2 => pieceHiIdx ONH X p1 < pieceLoIdx ONH X p2) := by
              rw [hnp_eq]
              split_ifs with hlt1 hlt2 <;> simp [pieceLoIdx, pieceHiIdx, hidx_ci] <;> omega
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro q hq
              simp only [List.mem_append] at hq
              rcases hq with h1 | h2 | h3
              · exact hpv.wf q (by simp [h1])
              · exact hnp_wf q h2
              · exact hpv.wf q (by simp [h3])
            · rw [List.pairwise_append, List.pairwise_append]
              refine ⟨(List.pairwise_append.mp hpv_ord).1, ⟨hnp_ord, (List.pairwise_cons.mp (List.pairwise_append.mp hpv_ord).2.1).2, ?_⟩, ?_⟩
              · intro q1 hq1 q2 hq2
                have hb1 := (hnp_bounds q1 hq1).2
                have hb2 := hrest_gt_hi q2 hq2
                omega
              · intro q1 hq1 q2 hq2
                have hb1 := hdone_lt_lo q1 (List.mem_reverse.mp hq1)
                rcases List.mem_append.mp hq2 with h2 | h3
                · have hb2 := (hnp_bounds q2 h2).1; omega
                · have hb2 := hrest_gt_hi q2 h3; omega
            · intro l r hm
              simp only [List.mem_append] at hm
              rcases hm with h1 | h2 | h3
              · have h0 := hpv.unreg_exact l r (by simp [h1])
                exact ⟨exactInterval_of_cuts_inside_disjoint h0.1 hcuts1_sub hcuts1_new
                  (hcuts1_disj_other (.unreg l r) (Or.inl (List.mem_reverse.mp h1))),
                  fun k hk hk1 hk2 => by rw [hst1_eq]; exact h0.2 k hk hk1 hk2⟩
              · rw [hnp_eq] at h2
                simp only [List.mem_append, List.mem_singleton, reduceCtorEq] at h2
                rcases h2 with (hL | hF) | hR
                · split_ifs at hL with hlt1
                  · simp only [List.mem_singleton, EvalPiece.unreg.injEq] at hL
                    rcases hL with ⟨rfl, rfl⟩
                    exact ⟨(hex_L hlt1).1, fun k hk hk1 hk2 => by rw [hst1_eq]; exact hex_p.2 k hk hk1 (by omega)⟩
                  · cases hL
                · exact False.elim hF
                · split_ifs at hR with hlt2
                  · simp only [List.mem_singleton, EvalPiece.unreg.injEq] at hR
                    rcases hR with ⟨rfl, rfl⟩
                    exact ⟨(hex_R hlt2).1, fun k hk hk1 hk2 => by rw [hst1_eq]; exact hex_p.2 k hk (by omega) hk2⟩
                  · cases hR
              · have h0 := hpv.unreg_exact l r (by simp [h3])
                exact ⟨exactInterval_of_cuts_inside_disjoint h0.1 hcuts1_sub hcuts1_new
                  (hcuts1_disj_other (.unreg l r) (Or.inr h3)),
                  fun k hk hk1 hk2 => by rw [hst1_eq]; exact h0.2 k hk hk1 hk2⟩
            · intro c hm hcu
              rw [hst1_eq] at hcu
              simp only [List.mem_append] at hm
              rcases hm with h1 | h2 | h3
              · exact exactInterval_of_cuts_inside_disjoint (hpv.reg_exact c (by simp [h1]) hcu)
                  hcuts1_sub hcuts1_new (hcuts1_disj_other (.reg c) (Or.inl (List.mem_reverse.mp h1)))
              · rw [hnp_eq] at h2
                simp only [List.mem_append, List.mem_singleton] at h2
                rcases h2 with (hL | heq) | hR
                · split_ifs at hL with hlt1
                  · simp only [List.mem_singleton, reduceCtorEq] at hL
                  · cases hL
                · cases heq; exact hex_ci
                · split_ifs at hR with hlt2
                  · simp only [List.mem_singleton, reduceCtorEq] at hR
                  · cases hR
              · exact exactInterval_of_cuts_inside_disjoint (hpv.reg_exact c (by simp [h3]) hcu)
                  hcuts1_sub hcuts1_new (hcuts1_disj_other (.reg c) (Or.inr h3))
            · intro c hpc
              rw [hst1_eq]
              rcases hpv.cover c hpc with hret | hreg | ⟨l, r, hunr, hl1, hl2⟩
              · exact Or.inl hret
              · right; left
                simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hreg ⊢
                rcases hreg with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inr h2)
              · simp only [List.mem_append, List.mem_cons] at hunr
                rcases hunr with h1 | (heq | h3)
                · exact Or.inr (Or.inr ⟨l, r, by simp [h1], hl1, hl2⟩)
                · cases heq
                  set k := (ONH.childOrder X).idxOf c
                  by_cases hk1 : k < t
                  · exact Or.inr (Or.inr ⟨lo, t - 1, by simp [hnp_eq, show lo < t by omega], hl1, by omega⟩)
                  · by_cases hk2 : t < k
                    · exact Or.inr (Or.inr ⟨t + 1, hi, by simp [hnp_eq, show t < hi by omega], by omega, hl2⟩)
                    · have hkt : k = t := by omega
                      have hlt_k := List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X c).mpr hpc)
                      have hceq : c = ci := by
                        have hget := List.getElem_idxOf hlt_k
                        simpa only [ci, ← hkt] using hget.symm
                      subst hceq
                      exact Or.inr (Or.inl (by simp [hnp_eq]))
                · exact Or.inr (Or.inr ⟨l, r, by simp [h3], hl1, hl2⟩)
          -- Verify `ZipperGhost` for `(doneRev, newPieces ++ rest)` under `(st1, ghost1)`!
          have hx_out_done : ∀ q ∈ doneRev, ∀ x,
              (match q with
               | .reg c => ONH.forest.IsAncestor c (ONH.leaf x)
               | .unreg l r => runLeafLo ONH X l ≤ (ONH.leafPos x).val ∧ (ONH.leafPos x).val < runLeafHi ONH X r) →
              st1.tent x = st.tent x := by
            intro q hq x hx
            apply htent1_out x
            have hd := hcuts1_disj_other q (Or.inl hq)
            cases q with
            | reg c =>
              have hm := (ONH.leafInterval_mem c x).mp hx
              omega
            | unreg l r => omega
          have hzg1 : ZipperGhost ONH X slotLo b u' v' cap' st1 ghost1 doneRev (newPieces ++ rest) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · refine ⟨fun c hc => by rw [hst1_eq]; exact hzg.done_ghost.1 c hc, fun l r hm => ?_⟩
              have h0 := hzg.done_ghost.2 l r hm
              have hgb := hgb_unchanged (.unreg l r) (Or.inl hm)
              have hlt_lo := hdone_lt_lo (.unreg l r) hm; dsimp only [pieceHiIdx] at hlt_lo
              refine ⟨fun k hk hk1 hk2 => ?_, hgb ▸ h0.2.1, ?_⟩
              · have hne : (ONH.childOrder X)[k]'hk ≠ ci := fun heq => by
                  have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp heq; omega
                show Function.update ghost.regd ci true _ = false
                rw [Function.update_of_ne hne]; exact h0.1 k hk hk1 hk2
              · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                exact ⟨x, hx1, hx2, hgb ▸ (htent1_le x).trans hx3⟩
            · intro c hc sl ex ps hs; rw [hst1_eq] at hs; exact hzg.done_align c hc sl ex ps hs
            · intro q hq
              cases q with
              | reg c =>
                intro x hx
                have hxeq : st1.tent x = st.tent x := hx_out_done (.reg c) hq x hx.1
                rw [hxeq]
                exact hzg.done_clean (.reg c) hq x ⟨hx.1, fun w hw1 hw2 => by rw [← hst1_eq]; exact hx.2 w hw1 hw2⟩
              | unreg l r =>
                intro x hx1 hx2
                have hxeq : st1.tent x = st.tent x := hx_out_done (.unreg l r) hq x ⟨hx1, hx2⟩
                rw [hxeq]
                exact hzg.done_clean (.unreg l r) hq x hx1 hx2
            · intro c hc
              rcases List.mem_append.mp hc with hnew | hrest
              · rw [hnp_eq] at hnew
                simp only [List.mem_append, List.mem_singleton] at hnew
                rcases hnew with (hL | heq) | hR
                · split_ifs at hL <;> simp at hL
                · cases heq; right
                  -- `xMin` is below `ci`, and `st1.tent xMin = z`? Wait: `st1.tent xMin ≤ z` AND `u' ≤ st1.tent xMin` (since `u' ≤ b` and `htent1_ge_b`)!
                  have hge_u : (u' : WithTop ℝ) ≤ st1.tent xMin :=
                    htent1_ge_b xMin u' (hx_tent ▸ WithTop.coe_le_coe.mpr huz) (by linarith)
                  have hle_z : st1.tent xMin ≤ (z : WithTop ℝ) := (htent1_le xMin).trans (le_of_eq hx_tent)
                  cases htx : st1.tent xMin with
                  | top => rw [htx] at hle_z; exact absurd hle_z (by simp)
                  | coe z' =>
                    rw [htx] at hge_u hle_z
                    have hz1 : u' ≤ z' := WithTop.coe_le_coe.mp hge_u
                    have hz2 : z' ≤ z := WithTop.coe_le_coe.mp hle_z
                    exact ⟨by rw [hst1_eq]; exact hex_p.2 t ht ht1 ht2,
                      xMin, hanc_ci, z', htx, hz1, by linarith, (WithTop.coe_le_coe.mpr hz2).trans hzcap⟩
                · split_ifs at hR <;> simp at hR
              · rcases hzg.todo_reg c (List.mem_cons_of_mem _ hrest) with ⟨sl, ex, ps, hs, h1, h2, h3, h4⟩ | ⟨hu, x, hax, z0, htz, h1, h2, h3⟩
                · exact Or.inl ⟨sl, ex, ps, by rwa [hst1_eq], h1, h2, h3, h4⟩
                · right
                  have hge_u : (u' : WithTop ℝ) ≤ st1.tent x :=
                    htent1_ge_b x u' (htz ▸ WithTop.coe_le_coe.mpr h1) (by linarith)
                  have hle_z : st1.tent x ≤ (z0 : WithTop ℝ) := (htent1_le x).trans (le_of_eq htz)
                  cases htx : st1.tent x with
                  | top => rw [htx] at hle_z; exact absurd hle_z (by simp)
                  | coe z' =>
                    rw [htx] at hge_u hle_z
                    have hz1 : u' ≤ z' := WithTop.coe_le_coe.mp hge_u
                    have hz2 : z' ≤ z0 := WithTop.coe_le_coe.mp hle_z
                    exact ⟨by rwa [hst1_eq], x, hax, z', htx, hz1, by linarith, (WithTop.coe_le_coe.mpr hz2).trans h3⟩
            · intro l r hm
              rcases List.mem_append.mp hm with hnew | hrest
              · rw [hnp_eq] at hnew
                simp only [List.mem_append, List.mem_singleton, reduceCtorEq] at hnew
                rcases hnew with (hL | hF) | hR
                · split_ifs at hL with hlt1
                  · simp only [List.mem_singleton, EvalPiece.unreg.injEq] at hL
                    rcases hL with ⟨hl_eq, hr_eq⟩; subst l; subst r
                    have hgb : ghost1.unregBound X lo (t - 1) = uL := by simp [ghost1, hlt1]
                    have huL_ge : slotLo ≤ uL := le_trans (by linarith) (le_max_left b _)
                    refine ⟨fun k hk hk1 hk2 => ?_, hgb ▸ huL_ge, ?_⟩
                    · have hne : (ONH.childOrder X)[k]'hk ≠ ci := fun heq => by
                        have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp heq; omega
                      show Function.update ghost.regd ci true _ = false
                      rw [Function.update_of_ne hne]; exact hzg_u.1 k hk hk1 (by omega)
                    · set cL := (ONH.childOrder X)[t - 1]'(by omega)
                      have hrep_in := ((runLeaf_spec ONH hXI (show lo ≤ t - 1 by omega) (by omega)).2.2 (ONH.rep cL)).mpr
                        ⟨t - 1, by omega, by omega, le_refl _, ONH.rep_below cL⟩
                      exact ⟨ONH.rep cL, hrep_in.1, hrep_in.2, hgb ▸ (hex_L hlt1).2⟩
                  · cases hL
                · exact False.elim hF
                · split_ifs at hR with hlt2
                  · simp only [List.mem_singleton, EvalPiece.unreg.injEq] at hR
                    rcases hR with ⟨hl_eq, hr_eq⟩; subst l; subst r
                    have hnot1 : ¬ (t + 1 = lo ∧ hi = t - 1 ∧ lo < t) := by omega
                    have hgb : ghost1.unregBound X (t + 1) hi = uR := by simp [ghost1, hnot1, hlt2]
                    have huR_ge : slotLo ≤ uR := le_trans (by linarith) (le_max_left b _)
                    refine ⟨fun k hk hk1 hk2 => ?_, hgb ▸ huR_ge, ?_⟩
                    · have hne : (ONH.childOrder X)[k]'hk ≠ ci := fun heq => by
                        have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp heq; omega
                      show Function.update ghost.regd ci true _ = false
                      rw [Function.update_of_ne hne]; exact hzg_u.1 k hk (by omega) hk2
                    · set cR := (ONH.childOrder X)[t + 1]'(by omega)
                      have hrep_in := ((runLeaf_spec ONH hXI (show t + 1 ≤ hi by omega) hwf_p.2).2.2 (ONH.rep cR)).mpr
                        ⟨t + 1, by omega, le_refl _, by omega, ONH.rep_below cR⟩
                      exact ⟨ONH.rep cR, hrep_in.1, hrep_in.2, hgb ▸ (hex_R hlt2).2⟩
                  · cases hR
              · have h0 := hzg.todo_unreg l r (List.mem_cons_of_mem _ hrest)
                have hgb := hgb_unchanged (.unreg l r) (Or.inr hrest)
                have hgt_hi := hrest_gt_hi (.unreg l r) hrest; dsimp only [pieceLoIdx] at hgt_hi
                refine ⟨fun k hk hk1 hk2 => ?_, hgb ▸ h0.2.1, ?_⟩
                · have hne : (ONH.childOrder X)[k]'hk ≠ ci := fun heq => by
                    have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp heq; omega
                  show Function.update ghost.regd ci true _ = false
                  rw [Function.update_of_ne hne]; exact h0.1 k hk hk1 hk2
                · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                  exact ⟨x, hx1, hx2, hgb ▸ (htent1_le x).trans hx3⟩
          -- Measure drops strictly by 3!
          have hmeas1 : zipperMeasure (newPieces ++ rest) < fuel := by
            rw [zipperMeasure_append, hnp_eq, zipperMeasure_append, zipperMeasure_append]
            simp only [zipperMeasure] at hmeas ⊢
            split_ifs <;> simp only [zipperMeasure] <;> omega
          -- CleanBefore preserved at `u'` since `u' ≤ b`!
          have hclean1 : CleanBefore st1 X u' := fun x ⟨hax, hact⟩ =>
            htent1_ge_b x u' (hclean x ⟨hax, fun w hw1 hw2 => by rw [← hst1_eq]; exact hact w hw1 hw2⟩) (by linarith)
          -- ExtDecrease for `splitRunAt`: any leaf outside `X` is outside `[lo..hi)`, so unchanged!
          have hext_sp : ExtDecrease ONH X u' st st1 := by
            intro z hz
            left; apply htent1_out z
            rintro ⟨hx1, hx2⟩
            have hinX := hrun_in_X lo hi hwf_p.1 hwf_p.2
            exact hz ((ONH.leafInterval_mem X z).mpr ⟨by omega, by omega⟩)
          -- Recurse on `(doneRev, newPieces ++ rest, cuts1, st1, ghost1)`!
          have hclip_todo1 : ∀ q ∈ newPieces ++ rest, ∀ w cPt, pieceAnc ONH X q w →
              ghost1.clipPt w = some cPt → ∀ lo' hi', env.cell = some (lo', hi') → cPt ≤ lo' := by
            intro q hq w cPt hpw hw_cl lo' hi' hcell
            rcases List.mem_append.mp hq with hnew | hrest
            · apply hclip_todo (.unreg lo hi) (List.mem_cons_self ..) w cPt _ hw_cl lo' hi' hcell
              rw [hnp_eq] at hnew
              simp only [List.mem_append, List.mem_singleton] at hnew
              rcases hnew with (hL | rfl) | hR
              · split_ifs at hL with hlt1
                · simp only [List.mem_singleton] at hL; subst hL
                  obtain ⟨k, hk, hk1, hk2, ha⟩ := hpw
                  exact ⟨k, hk, hk1, by omega, ha⟩
                · cases hL
              · exact ⟨t, ht, ht1, ht2, hpw⟩
              · split_ifs at hR with hlt2
                · simp only [List.mem_singleton] at hR; subst hR
                  obtain ⟨k, hk, hk1, hk2, ha⟩ := hpw
                  exact ⟨k, hk, by omega, hk2, ha⟩
                · cases hR
            · exact hclip_todo q (List.mem_cons_of_mem _ hrest) w cPt hpw hw_cl lo' hi' hcell
          obtain ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, h3, h4, h5, h5c, h6, h7, h8, h9, h9b, h10, h11, h12, h13, h14, h15, hpot⟩ :=
            ih doneRev (newPieces ++ rest) cuts1 st1 ghost1 onStack hmeas1 hinv1 hg1 hstack hstack_strict
              hclip_todo1 hclip_all ⟨by rw [hst1_eq]; exact hX_not.1, by rw [hst1_eq]; exact hX_not.2⟩ hclean1 hpv1 hzg1 hf1 hlife1 hbefore1 havail1 hcap hdone1
          -- Bound the potential transition across `splitRunAt`!
          have hci_unreg : ghost.regd ci = false := hzg_u.1 t ht ht1 ht2
          have hpot_drop : evalPot ONH st1 ghost1 onStack + (splitFindminSFM.remCost st.sfm : ℝ) =
              evalPot ONH st ghost onStack + (splitFindminSFM.remCost st1.sfm : ℝ) - regBudget ONH ci := by
            unfold evalPot
            have hreg_sum : (∑ u : Fin ONH.K, if ghost1.regd u = false then regBudget ONH u else 0) =
                (∑ u : Fin ONH.K, if ghost.regd u = false then regBudget ONH u else 0) - regBudget ONH ci := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ci), ← Finset.sum_erase_add _ _ (Finset.mem_univ ci)]
              have h1ci : (if ghost1.regd ci = false then regBudget ONH ci else 0) = 0 := by
                simp [ghost1, Function.update_self]
              have h0ci : (if ghost.regd ci = false then regBudget ONH ci else 0) = regBudget ONH ci := by
                simp [hci_unreg]
              have hrest_eq : ∑ u ∈ Finset.univ.erase ci, (if ghost1.regd u = false then regBudget ONH u else 0) =
                  ∑ u ∈ Finset.univ.erase ci, (if ghost.regd u = false then regBudget ONH u else 0) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                have hne : u ≠ ci := (Finset.mem_erase.mp hu).1
                simp [ghost1, Function.update_of_ne hne]
              rw [h1ci, h0ci, hrest_eq]; ring
            have hlive_eq : ∑ u : Fin ONH.K, (if onStack u then 0 else liveNodePot ONH st1 ghost1 u) =
                ∑ u : Fin ONH.K, (if onStack u then 0 else liveNodePot ONH st ghost u) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              split_ifs with hst
              · rfl
              · have hu_ne_X : u ≠ X := fun h => hst (h ▸ hstack X (ONH.forest.isAncestor_refl X))
                unfold liveNodePot
                rw [hst1_eq]
                cases st.status u with
                | unopened => rfl
                | retired => rfl
                | live slU exU psU =>
                  dsimp only
                  congr 2; apply List.map_congr_left; intro q _
                  cases q with
                  | reg c => unfold piecePotBefore; simp only [hst1_eq]; rfl
                  | unreg l r => unfold piecePotBefore; simp only [ghost1, hu_ne_X, false_and, ↓reduceIte]
            rw [hem1, hst1_eq, hreg_sum, hlive_eq]; ring
          -- Bound `(newPieces.map (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum ≤ regBudget ONH ci - evalC0`!
          have hnp_pot : (newPieces.map (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum ≤
              regBudget ONH ci - evalC0 := by
            have hci_pot : piecePotBefore ONH st1 ghost1 X slotLo cl (.reg ci) =
                evalC0 * (5 + 2 * (ONH.S ci / ONH.nu X)) := by
              unfold piecePotBefore; dsimp only; rw [hst1_eq, hex_p.2 t ht ht1 ht2]
            have hL_pot : ((if lo < t then [EvalPiece.unreg lo (t - 1)] else []).map
                (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum ≤
                evalC0 * (4 + 2 * (ONH.S ci / ONH.nu X) +
                  2 * ((if 0 < t then ONH.gap X (t - 1) else 0) / ONH.nu X)) := by
              by_cases hlt1 : lo < t
              · simp only [hlt1, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  show 0 < t by omega]
                unfold piecePotBefore; dsimp only
                have hgb : ghost1.unregBound X lo (t - 1) = uL := by simp [ghost1, hlt1]
                rw [hgb]
                have huL_ge : slotLo ≤ uL := le_trans (by linarith) (le_max_left b _)
                have huL_le : uL ≤ slotLo + ONH.nu X + ONH.S ci + ONH.gap X (t - 1) := by
                  apply max_le
                  · have := ONH.S_nonneg ci; have := ONH.gap_nonneg X (t - 1); linarith
                  · linarith
                have hrv := remVisits_le_real hnuX huL_ge cl
                have hdiv : (uL - slotLo) / ONH.nu X ≤ 1 + ONH.S ci / ONH.nu X + ONH.gap X (t - 1) / ONH.nu X := by
                  rw [div_le_iff₀ hnuX]
                  have heq : (1 + ONH.S ci / ONH.nu X + ONH.gap X (t - 1) / ONH.nu X) * ONH.nu X =
                      ONH.nu X + ONH.S ci + ONH.gap X (t - 1) := by field_simp [ne_of_gt hnuX]
                  linarith
                nlinarith [hC0_pos]
              · simp only [hlt1, ↓reduceIte, List.map_nil, List.sum_nil]
                have h1 : 0 ≤ ONH.S ci / ONH.nu X := div_nonneg (ONH.S_nonneg ci) (le_of_lt hnuX)
                have h2 : 0 ≤ (if 0 < t then ONH.gap X (t - 1) else 0) / ONH.nu X := by
                  split_ifs; exact div_nonneg (ONH.gap_nonneg X _) (le_of_lt hnuX); exact div_nonneg (le_refl 0) (le_of_lt hnuX)
                nlinarith [hC0_pos]
            have hR_pot : ((if t < hi then [EvalPiece.unreg (t + 1) hi] else []).map
                (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum ≤
                evalC0 * (4 + 2 * (ONH.S ci / ONH.nu X) +
                  2 * ((if t + 1 < (ONH.childOrder X).length then ONH.gap X t else 0) / ONH.nu X)) := by
              by_cases hlt2 : t < hi
              · simp only [hlt2, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                  show t + 1 < (ONH.childOrder X).length by omega]
                unfold piecePotBefore; dsimp only
                have hnot1 : ¬ (t + 1 = lo ∧ hi = t - 1 ∧ lo < t) := by omega
                have hgb : ghost1.unregBound X (t + 1) hi = uR := by simp [ghost1, hnot1, hlt2]
                rw [hgb]
                have huR_ge : slotLo ≤ uR := le_trans (by linarith) (le_max_left b _)
                have huR_le : uR ≤ slotLo + ONH.nu X + ONH.S ci + ONH.gap X t := by
                  apply max_le
                  · have := ONH.S_nonneg ci; have := ONH.gap_nonneg X t; linarith
                  · linarith
                have hrv := remVisits_le_real hnuX huR_ge cl
                have hdiv : (uR - slotLo) / ONH.nu X ≤ 1 + ONH.S ci / ONH.nu X + ONH.gap X t / ONH.nu X := by
                  rw [div_le_iff₀ hnuX]
                  have heq : (1 + ONH.S ci / ONH.nu X + ONH.gap X t / ONH.nu X) * ONH.nu X =
                      ONH.nu X + ONH.S ci + ONH.gap X t := by field_simp [ne_of_gt hnuX]
                  linarith
                nlinarith [hC0_pos]
              · simp only [hlt2, ↓reduceIte, List.map_nil, List.sum_nil]
                have h1 : 0 ≤ ONH.S ci / ONH.nu X := div_nonneg (ONH.S_nonneg ci) (le_of_lt hnuX)
                have h2 : 0 ≤ (if t + 1 < (ONH.childOrder X).length then ONH.gap X t else 0) / ONH.nu X := by
                  split_ifs; exact div_nonneg (ONH.gap_nonneg X _) (le_of_lt hnuX); exact div_nonneg (le_refl 0) (le_of_lt hnuX)
                nlinarith [hC0_pos]
            have hreg_eq : regBudget ONH ci =
                evalC0 * (14 + 6 * (ONH.S ci / ONH.nu X) +
                  2 * ((if 0 < t then ONH.gap X (t - 1) else 0) / ONH.nu X) +
                  2 * ((if t + 1 < (ONH.childOrder X).length then ONH.gap X t else 0) / ONH.nu X)) := by
              unfold regBudget; rw [hp_ci]; dsimp only; rw [hidx_ci]
            rw [hnp_eq, List.map_append, List.map_append, List.sum_append, List.sum_append,
              List.map_singleton, List.sum_singleton, hci_pot, hreg_eq]
            linarith only [hL_pot, hR_pot]
          have hdone_pot_eq : (doneRev.map (piecePotAfter ONH st1 ghost1 X slotLo cl)).sum =
              (doneRev.map (piecePotAfter ONH st ghost X slotLo cl)).sum := by
            congr 1; apply List.map_congr_left; intro q hq
            cases q with
            | reg c => simp [piecePotAfter, hst1_eq]
            | unreg l r => simp [piecePotAfter, hgb_unchanged (.unreg l r) (Or.inl hq)]
          have hrest_pot_eq : (rest.map (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum =
              (rest.map (piecePotBefore ONH st ghost X slotLo cl)).sum := by
            congr 1; apply List.map_congr_left; intro q hq
            cases q with
            | reg c => simp [piecePotBefore, hst1_eq]
            | unreg l r => simp [piecePotBefore, hgb_unchanged (.unreg l r) (Or.inr hq)]
          have hpp_nn : 0 ≤ piecePotBefore ONH st ghost X slotLo cl (.unreg lo hi) :=
            piecePotBefore_nonneg ONH st ghost hXI slotLo cl (.unreg lo hi)
          refine ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, Finset.Subset.trans hcuts1_sub h3, ?_, ?_, h5c, ?_,
            fun y => (h7 y).trans (htent1_le y), fun y d hy => h8 y d (hem1 ▸ hy),
            fun w hw => h9 w (hst1_eq ▸ hw), fun w hw => h9b w (hst1_eq ▸ hw),
            fun y t' hy ht' => h10 y t' (htent1_ge_b y t' hy (by linarith)) ht',
            extDecrease_trans hext_sp h11 (le_refl u'), h12, h13, h14, h15, ?_⟩
          · intro k hk
            rcases h4 k hk with hm1 | hX
            · rcases hcuts1_new k hm1 with hm0 | ⟨hk1, hk2⟩
              · exact Or.inl hm0
              · have hinX := hrun_in_X lo hi hwf_p.1 hwf_p.2; exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr hX
          · intro w hw
            have ⟨hs1, hc1, hr1, hu1⟩ := h5 w hw
            have hw_ne_ci : w ≠ ci := by
              rintro rfl
              rcases hw with hnot | heq
              · exact hnot (ONH.forest.isAncestor_parent hp_ci)
              · have := ONH.forest.depth_parent ci X hp_ci; rw [heq] at this; omega
            refine ⟨hs1.trans (congrFun hst1_eq w), hc1, hr1.trans (Function.update_of_ne hw_ne_ci _ _), fun hwX => ?_⟩
            rw [hu1 hwX]; funext l r; simp [ghost1, hwX]
          · intro y hy; exact (h6 y hy).trans (congrFun hem1 y)
          · simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
            rw [List.map_append, List.sum_append, hdone_pot_eq, hrest_pot_eq] at hpot
            simp only [List.map_cons, List.sum_cons]
            have hcq : ((queryRunMin aux X lo st).cost : ℝ) ≤ 5005 := by exact_mod_cast hq.2
            have hcc : ((checkDue u' v' cap' ke.key).cost : ℝ) ≤ 4 := by exact_mod_cast hcd.2
            have hcsp : ((splitRunAt aux X b z lo hi xMin st).cost : ℝ) + (splitFindminSFM.remCost st1.sfm : ℝ) ≤
                10100 * (treeQueryOverhead : ℝ) + (splitFindminSFM.remCost st.sfm : ℝ) := by exact_mod_cast hsp_cost
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            push_cast
            linarith only [hpot, hpot_drop, hnp_pot, hpp_nn, hcq, hcc, hcsp, hC0_val, hκ]
      | reg c =>
        -- Registered child `.reg c`: call `visitChild c u' v' cap' (some b) st`!
        have hmem_p : EvalPiece.reg c ∈ doneRev.reverse ++ (.reg c :: rest) := by simp
        have hpc : ONH.forest.parent c = some X := hpv.wf (.reg c) hmem_p
        have hX_anc_c : ONH.forest.IsAncestor X c := ONH.forest.isAncestor_parent hpc
        have hc_ne_X : c ≠ X := fun h => by have := ONH.forest.depth_parent c X hpc; rw [h] at this; omega
        have hc_not_stack : ¬ onStack c := hstack_strict c hX_anc_c hc_ne_X
        have hanc_c_stack : ∀ A, ONH.forest.IsAncestor A c → A ≠ c → onStack A := fun A hAc hne =>
          hstack A (ONH.forest.isAncestor_of_parent_ne hpc hAc hne)
        have hclean_c : CleanBefore st c u' := fun x ⟨hac, hact⟩ =>
          hclean x ⟨ONH.forest.isAncestor_trans hX_anc_c hac, fun w hw1 hw2 => by
            by_cases hwX : w = X
            · subst hwX; exact hX_not.2
            · have hcw : ONH.forest.IsAncestor c w := by
                have hlt_d : ONH.forest.depth X < ONH.forest.depth w := by
                  rcases lt_or_eq_of_le hw1.1 with h | h
                  · exact h
                  · exfalso; apply hwX; have := hw1.2; rw [h, ONH.forest.ancestorAt_depth] at this; exact this
                have hdc := ONH.forest.depth_parent c X hpc
                have hdep : ONH.forest.depth c ≤ ONH.forest.depth w := by omega
                have ha1 := ONH.forest.isAncestor_ancestorAt hdep
                have hd1 := ONH.forest.depth_ancestorAt hdep
                have heq := ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_trans ha1 hw2) hac hd1
                rwa [heq] at ha1
              exact hact w hcw hw2⟩
        have hzg_c := hzg.todo_reg c (List.mem_cons_self ..)
        have hlive_c : ∀ sl ex ps, st.status c = .live sl ex ps →
            ParentAlign ONH c sl ex (some b) ∧ (ghost.clipPt c).getD sl = u' ∧ (u' : WithTop ℝ) ≤ cap' := by
          intro sl ex ps hs
          rcases hzg_c with ⟨sl0, ex0, ps0, hs0, _, h1, h2, h3⟩ | ⟨hu, _⟩
          · rw [hs] at hs0; cases hs0; exact ⟨h1, h2, h3⟩
          · rw [hs] at hu; cases hu
        have hstack_c_strict : ∀ w, ONH.forest.IsAncestor c w → w ≠ c → ¬ onStack w := fun w hcw _ =>
          hstack_strict w (ONH.forest.isAncestor_trans hX_anc_c hcw) (fun h => by
            subst w; have := ONH.forest.depth_parent c X hpc; have := hcw.1; omega)
        have hclip_c : ∀ w cPt, ONH.forest.IsAncestor c w → ghost.clipPt w = some cPt →
            ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo := fun w cPt hcw =>
          hclip_todo (.reg c) (List.mem_cons_self ..) w cPt hcw
        have hanc_c_not_unop : ∀ A, ONH.forest.IsAncestor A c → A ≠ c → st.status A ≠ .unopened := by
          intro A hAc hne hAun
          have hdc := ONH.forest.depth_parent c X hpc
          have hlt : ONH.forest.depth A < ONH.forest.depth c := by
            have := hAc.1
            by_contra hge; push Not at hge
            exact hne (ONH.forest.isAncestor_of_eq_depth hAc (ONH.forest.isAncestor_refl c) (by omega))
          have hAX : ONH.forest.IsAncestor A X := by
            have hdep : ONH.forest.depth A ≤ ONH.forest.depth X := by omega
            have ha1 := ONH.forest.isAncestor_ancestorAt hdep
            have hd1 := ONH.forest.depth_ancestorAt hdep
            have heq := ONH.forest.isAncestor_of_eq_depth (ONH.forest.isAncestor_trans ha1 hX_anc_c) hAc hd1
            rwa [heq] at ha1
          exact hX_not.1 (hinv.unopened_desc A X hAun hAX)
        have hpost := (hvc c u' v' cap' b cuts st ghost onStack hpc huv hinv hg hc_not_stack hanc_c_stack
          hanc_c_not_unop hstack_c_strict hclip_c hclean_c hw_child hlive_c (hpv.reg_exact c hmem_p)).ex
        obtain ⟨cuts1, ghost1, hinv1, hg1, hcuts1_sub, hcuts1_new, hloc1, hclip1_c, hem_out1, htent1_le, hem_mon1,
          hret_mon1, hunop_mon1, htent1_ge_u, hext1, hclean_c1, hlive_c1, hopen_c1, hcost1⟩ := hpost
        set st1 := (visitChild c u' v' cap' (some b) st).val
        have hf1 : FeasInv ONH H.sources st1 :=
          hvcf c u' v' cap' b cuts st ghost onStack hpc huv hinv hg hc_not_stack hanc_c_stack
            hanc_c_not_unop hstack_c_strict hclip_c hclean_c hw_child hlive_c (hpv.reg_exact c hmem_p) hf
        have hX_not_anc_c : ¬ ONH.forest.IsAncestor c X := fun h => by
          have := ONH.forest.depth_parent c X hpc; have := h.1; omega
        have hX_loc1 := hloc1 X hX_not_anc_c
        -- Helper: every piece `q ∈ doneRev ∨ q ∈ rest` has child indices ≠ `idx c`, hence disjoint from `c`'s subtree!
        have hpv_ord := hpv.ordered
        have hidx_c := (ONH.childOrder X).idxOf c
        have hidx_c_lt : (ONH.childOrder X).idxOf c < (ONH.childOrder X).length :=
          List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X c).mpr hpc)
        have hget_c : (ONH.childOrder X)[(ONH.childOrder X).idxOf c]'hidx_c_lt = c := List.getElem_idxOf hidx_c_lt
        have hdone_lt_c : ∀ q ∈ doneRev, pieceHiIdx ONH X q < (ONH.childOrder X).idxOf c := fun q hq =>
          (List.pairwise_append.mp hpv_ord).2.2 q (List.mem_reverse.mpr hq) (.reg c) (List.mem_cons_self ..)
        have hrest_gt_c : ∀ q ∈ rest, (ONH.childOrder X).idxOf c < pieceLoIdx ONH X q := fun q hq =>
          (List.pairwise_cons.mp (List.pairwise_append.mp hpv_ord).2.1).1 q hq
        have hbefore_c : ProtectedBefore H ONH st c u' := by
          intro y hy hcy ht
          exact hbefore y hy (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpc) hcy) ht
        have hearlier_c : ∀ d, ONH.forest.parent d = some X →
            (ONH.childOrder X).idxOf d < (ONH.childOrder X).idxOf c →
            ProtectedBefore H ONH st d v' :=
          protectedBefore_earlier_child H st X v' cuts doneRev (.reg c) rest hpv hlife hdone
        have havail_c : ∀ y, H.Protected y → ONH.forest.IsAncestor c (ONH.leaf y) →
            targetDist phys H.sources (D.proj y) < (v' : WithTop ℝ) → st.emitted y = ⊤ → Nonempty (AvailableSuffix H st c y) := by
          intro y hy hcy htime htop
          obtain ⟨A⟩ := havail y hy
            (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpc) hcy) htime htop
          apply availableSuffix_child_of_crossings_processed H st ⟨hf.tent_feas, hf.emit_feas⟩
            hlife.emitted_exact hinv.emit_relaxed A hcy htop
          intro a b0 pre e hs hd post hXa hXb hna hstay hlen
          exact tight_crossing_predecessor_processed H st hXI hpc u' v'
            (by linarith [hb_eq]) hbefore hearlier_c A
            htime a b0 pre e hs hd post hXa hna hstay hlen
        have hcap_c : ∀ y, ONH.forest.IsAncestor c (ONH.leaf y) →
            targetDist phys H.sources (D.proj y) ≤ cap' := by
          intro y hcy
          exact hcap y (ONH.forest.isAncestor_trans (ONH.forest.isAncestor_parent hpc) hcy)
        have hsem_c := hvcp c u' v' cap' b cuts st ghost onStack hpc huv hinv hg hc_not_stack hanc_c_stack
          hanc_c_not_unop hstack_c_strict hclip_c hclean_c hw_child hlive_c (hpv.reg_exact c hmem_p)
          hf hlife hbefore_c havail_c hcap_c
        have hlife1 : ProtectedLifecycle H ONH st1 := hsem_c.1
        have hbefore1 := protectedBefore_preserved H st st1 hem_mon1 hbefore
        have hdone_base := protectedDone_preserved H st st1 hem_mon1 hdone
        have havail1 : ∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
            targetDist phys H.sources (D.proj y) < (v' : WithTop ℝ) → st1.emitted y = ⊤ → Nonempty (AvailableSuffix H st1 X y) := by
          intro y hy hxy htime htop
          have htop0 : st.emitted y = ⊤ := by
            cases he : st.emitted y with
            | top => rfl
            | coe d => have hm := hem_mon1 y d he; rw [htop] at hm; cases hm
          obtain ⟨A⟩ := havail y hy hxy htime htop0
          exact availableSuffix_preserved H st st1 ⟨hf1.tent_feas, hf1.emit_feas⟩
            hlife1.emitted_exact hinv1.emit_relaxed htent1_le A htop
        have hchild_not_c : ∀ c', ONH.forest.parent c' = some X → c' ≠ c → ¬ ONH.forest.IsAncestor c c' := by
          intro c' hpc' hne ha
          have hd1 := ONH.forest.depth_parent c X hpc
          have hd2 := ONH.forest.depth_parent c' X hpc'
          have heq := ha.2; rw [hd1, ← hd2, ONH.forest.ancestorAt_depth] at heq; exact hne heq
        have hcuts1_disj_other : ∀ q, (q ∈ doneRev ∨ q ∈ rest) →
            match q with
            | .reg c' => ONH.leafHi c ≤ ONH.leafLo c' ∨ ONH.leafHi c' ≤ ONH.leafLo c
            | .unreg l r => ONH.leafHi c ≤ runLeafLo ONH X l ∨ runLeafHi ONH X r ≤ ONH.leafLo c := by
          intro q hq
          have hwf_q := hpv.wf q (by rcases hq with h | h <;> simp [h])
          cases q with
          | reg c' =>
            have hic' := List.idxOf_lt_length_iff.mpr ((ONH.childOrder_mem X c').mpr hwf_q)
            have hgc' : (ONH.childOrder X)[(ONH.childOrder X).idxOf c']'hic' = c' := List.getElem_idxOf hic'
            rcases hq with h | h
            · right; have hle := hidx_lt_leaf _ _ hic' hidx_c_lt (hdone_lt_c (.reg c') h); rwa [hgc', hget_c] at hle
            · left; have hle := hidx_lt_leaf _ _ hidx_c_lt hic' (hrest_gt_c (.reg c') h); rwa [hgc', hget_c] at hle
          | unreg l r =>
            rcases hq with h | h
            · right; have hle := hidx_lt_leaf r _ hwf_q.2 hidx_c_lt (hdone_lt_c (.unreg l r) h)
              simpa [runLeafHi, hwf_q.2, hget_c] using hle
            · left; have hle := hidx_lt_leaf _ l hidx_c_lt (by omega) (hrest_gt_c (.unreg l r) h)
              simpa [runLeafLo, show l < (ONH.childOrder X).length by omega, hget_c] using hle
        -- `done_clean` is preserved across `visitChild c` using `ExtDecrease` + `light_arc_backward_ge_nu`!
        have hdone_clean1 : ∀ q ∈ doneRev, match q with
            | .reg c1 => ∀ x, ActiveUnder st1 c1 x → (v' : WithTop ℝ) ≤ st1.tent x ∨ cap' < st1.tent x
            | .unreg l r => ∀ x, runLeafLo ONH X l ≤ (ONH.leafPos x).val → (ONH.leafPos x).val < runLeafHi ONH X r →
                (v' : WithTop ℝ) ≤ st1.tent x ∨ cap' < st1.tent x := by
          have hback_clean : ∀ c1 x, ONH.forest.parent c1 = some X →
              (ONH.childOrder X).idxOf c1 < (ONH.childOrder X).idxOf c →
              ONH.forest.IsAncestor c1 (ONH.leaf x) →
              ((v' : WithTop ℝ) ≤ st.tent x ∨ cap' < st.tent x) →
              ((v' : WithTop ℝ) ≤ st1.tent x ∨ cap' < st1.tent x) := by
            intro c1 x hpc1 hlt_idx hax hold
            have hne1 : c1 ≠ c := fun h => by subst c1; omega
            have hnot_c_x : ¬ ONH.forest.IsAncestor c (ONH.leaf x) := fun hcx => by
              have h1 := ONH.forest.depth_parent c X hpc
              have h2 := ONH.forest.depth_parent c1 X hpc1
              exact hne1 (ONH.forest.isAncestor_of_eq_depth hax hcx (by omega))
            rcases hext1 x hnot_c_x with heq | ⟨y, e, hy, he, hdst, hle⟩
            · rw [heq]; exact hold
            · left
              have hge_nu := light_arc_backward_ge_nu ONH hXI hpc1 hpc hlt_idx hy hax he hdst
              exact (WithTop.coe_le_coe.mpr (by linarith)).trans hle
          intro q hq
          have hwf_q := hpv.wf q (by simp [hq])
          cases q with
          | reg c1 =>
            intro x ⟨hax, hact1⟩
            have hact0 : ActiveUnder st c1 x := ⟨hax, fun w hw1 hw2 => by
              have hw_not_c : ¬ ONH.forest.IsAncestor c w := fun hcw => by
                have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) hq; dsimp only [pieceHiIdx] at this; omega
                exact hchild_not_c c1 hwf_q hne (by
                  have h1 := ONH.forest.depth_parent c X hpc
                  have h2 := ONH.forest.depth_parent c1 X hwf_q
                  have hanc_eq := ONH.forest.isAncestor_of_eq_depth hcw hw1 (by omega)
                  rw [hanc_eq]; exact ONH.forest.isAncestor_refl c1)
              rw [← (hloc1 w hw_not_c).1]; exact hact1 w hw1 hw2⟩
            exact hback_clean c1 x hwf_q (hdone_lt_c (.reg c1) hq) hax (hzg.done_clean (.reg c1) hq x hact0)
          | unreg l r =>
            intro x hx1 hx2
            obtain ⟨t, ht, ht1, ht2, hanc_t⟩ := ((runLeaf_spec ONH hXI hwf_q.1 hwf_q.2).2.2 x).mp ⟨hx1, hx2⟩
            have hpt := (ONH.childOrder_mem X _).mp (List.getElem_mem ht)
            have hidx_t : (ONH.childOrder X).idxOf ((ONH.childOrder X)[t]'ht) = t := by
              have hlt := List.idxOf_lt_length_iff.mpr (List.getElem_mem ht)
              exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (List.getElem_idxOf hlt)
            have hlt_r := hdone_lt_c (.unreg l r) hq; dsimp only [pieceHiIdx] at hlt_r
            exact hback_clean _ x hpt (by omega) hanc_t (hzg.done_clean (.unreg l r) hq x hx1 hx2)
        -- Helper: other pieces (`doneRev` and `rest`) have completely unchanged `piecePot`!
        have hdone_pot_eq : (doneRev.map (piecePotAfter ONH st1 ghost1 X slotLo cl)).sum =
            (doneRev.map (piecePotAfter ONH st ghost X slotLo cl)).sum := by
          congr 1; apply List.map_congr_left; intro q hq
          cases q with
          | reg c1 =>
            have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) hq; dsimp only [pieceHiIdx] at this; omega
            have hpc1 := hpv.wf (.reg c1) (by simp [hq])
            simp [piecePotAfter, (hloc1 c1 (hchild_not_c c1 hpc1 hne)).1]
          | unreg l r => simp [piecePotAfter, hX_loc1.2.2.2]
        have hrest_pot_eq : (rest.map (piecePotBefore ONH st1 ghost1 X slotLo cl)).sum =
            (rest.map (piecePotBefore ONH st ghost X slotLo cl)).sum := by
          congr 1; apply List.map_congr_left; intro q hq
          cases q with
          | reg c1 =>
            have hne : c1 ≠ c := fun h => by subst c1; have := hrest_gt_c (.reg c) hq; dsimp only [pieceLoIdx] at this; omega
            have hpc1 := hpv.wf (.reg c1) (by simp [hq])
            simp [piecePotBefore, (hloc1 c1 (hchild_not_c c1 hpc1 hne)).1]
          | unreg l r => simp [piecePotBefore, hX_loc1.2.2.2]
        have hclean1 : CleanBefore st1 X u' := fun x ⟨hax, hact1⟩ =>
          htent1_ge_u x u' (hclean x ⟨hax, fun w hw1 hw2 => fun hret => hact1 w hw1 hw2 (hret_mon1 w hret)⟩) (le_refl u')
        have hmeas_rest : zipperMeasure rest < fuel := by simp only [zipperMeasure] at hmeas; omega
        have hc_sub_X := leafInterval_subset_of_anc ONH hX_anc_c
        have hclip1_all : ∀ w cPt, ONH.forest.IsAncestor X w → w ≠ X → ghost1.clipPt w = some cPt →
            ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v' = hi ∧ cPt = hi) := by
          intro w cPt hXw hwX hw_cl lo hi hcell
          by_cases hcw : ONH.forest.IsAncestor c w
          · exact hclip1_c w cPt hcw hw_cl lo hi hcell
          · rw [(hloc1 w hcw).2.1] at hw_cl
            exact hclip_all w cPt hXw hwX hw_cl lo hi hcell
        have hclip1_todo : ∀ q ∈ rest, ∀ w cPt, pieceAnc ONH X q w →
            ghost1.clipPt w = some cPt → ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo := by
          intro q hq w cPt hpw hw_cl lo hi hcell
          have hnot_c : ¬ ONH.forest.IsAncestor c w := by
            intro hcw
            cases q with
            | reg c1 =>
              have hne : c1 ≠ c := fun h => by subst c1; have := hrest_gt_c (.reg c) hq; dsimp only [pieceLoIdx] at this; omega
              have hpc1 := hpv.wf (.reg c1) (by simp [hq])
              have h1 := ONH.forest.depth_parent c X hpc
              have h2 := ONH.forest.depth_parent c1 X hpc1
              exact hne (ONH.forest.isAncestor_of_eq_depth hpw hcw (by omega))
            | unreg l r =>
              obtain ⟨k, hk, hk1, hk2, hkw⟩ := hpw
              have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
              have hne : (ONH.childOrder X)[k]'hk ≠ c := fun heq => by
                have hk_eq := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm)
                have := hrest_gt_c (.unreg l r) hq; dsimp only [pieceLoIdx] at this; omega
              have h1 := ONH.forest.depth_parent c X hpc
              have h2 := ONH.forest.depth_parent _ X hpk
              exact hne (ONH.forest.isAncestor_of_eq_depth hkw hcw (by omega))
          rw [(hloc1 w hnot_c).2.1] at hw_cl
          exact hclip_todo q (List.mem_cons_of_mem _ hq) w cPt hpw hw_cl lo hi hcell
        simp only [scanZipper, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        cases hsc1 : st1.status c with
        | unopened =>
          exfalso
          rcases hzg_c with ⟨sl0, ex0, ps0, hs0, _⟩ | ⟨hu, hex_w⟩
          · exact hunop_mon1 c (by rw [hs0]; intro h; cases h) hsc1
          · exact hopen_c1 hu hex_w hsc1
        | retired =>
          have hdone1 := hdone_base
          have hpv1 : PiecesValid ONH X cuts1 st1 (doneRev.reverse ++ rest) := by
            refine ⟨fun q hq => hpv.wf q (by simp only [List.mem_append] at hq ⊢; rcases hq with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)),
              ?_, ?_, ?_, ?_⟩
            · rw [List.pairwise_append]
              refine ⟨(List.pairwise_append.mp hpv_ord).1, (List.pairwise_cons.mp (List.pairwise_append.mp hpv_ord).2.1).2,
                fun q1 hq1 q2 hq2 => by have := hdone_lt_c q1 (List.mem_reverse.mp hq1); have := hrest_gt_c q2 hq2; omega⟩
            · intro l r hm
              have hq_or : EvalPiece.unreg l r ∈ doneRev ∨ EvalPiece.unreg l r ∈ rest := by
                simp only [List.mem_append, List.mem_reverse] at hm; exact hm
              have h0 := hpv.unreg_exact l r (by rcases hq_or with h | h <;> simp [h])
              refine ⟨exactInterval_of_cuts_inside_disjoint h0.1 hcuts1_sub hcuts1_new (hcuts1_disj_other (.unreg l r) hq_or),
                fun k hk hk1 hk2 => ?_⟩
              have hne : (ONH.childOrder X)[k]'hk ≠ c := by
                intro heq
                have hk_eq : k = (ONH.childOrder X).idxOf c :=
                  (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm)
                rcases hq_or with h | h
                · have := hdone_lt_c (.unreg l r) h; dsimp only [pieceHiIdx] at this; omega
                · have := hrest_gt_c (.unreg l r) h; dsimp only [pieceLoIdx] at this; omega
              have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
              rw [(hloc1 _ (hchild_not_c _ hpk hne)).1]; exact h0.2 k hk hk1 hk2
            · intro c1 hm hc1u
              have hq_or : EvalPiece.reg c1 ∈ doneRev ∨ EvalPiece.reg c1 ∈ rest := by
                simp only [List.mem_append, List.mem_reverse] at hm; exact hm
              have hne : c1 ≠ c := by
                intro heq; subst c1; rcases hq_or with h | h
                · have := hdone_lt_c (.reg c) h; dsimp only [pieceHiIdx] at this; omega
                · have := hrest_gt_c (.reg c) h; dsimp only [pieceLoIdx] at this; omega
              have hpc1 := hpv.wf (.reg c1) (by rcases hq_or with h | h <;> simp [h])
              rw [(hloc1 c1 (hchild_not_c c1 hpc1 hne)).1] at hc1u
              exact exactInterval_of_cuts_inside_disjoint (hpv.reg_exact c1 (by rcases hq_or with h | h <;> simp [h]) hc1u)
                hcuts1_sub hcuts1_new (hcuts1_disj_other (.reg c1) hq_or)
            · intro c1 hpc1
              by_cases heq : c1 = c
              · subst c1; exact Or.inl hsc1
              · rw [(hloc1 c1 (hchild_not_c c1 hpc1 heq)).1]
                rcases hpv.cover c1 hpc1 with hret | hreg | ⟨l, r, hunr, hl1, hl2⟩
                · exact Or.inl hret
                · right; left
                  simp only [List.mem_append, List.mem_cons] at hreg ⊢
                  rcases hreg with h1 | (h2 | h3)
                  · exact Or.inl h1
                  · cases h2; exact absurd rfl heq
                  · exact Or.inr h3
                · exact Or.inr (Or.inr ⟨l, r, by simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hunr ⊢; exact hunr, hl1, hl2⟩)
          have hzg1 : ZipperGhost ONH X slotLo b u' v' cap' st1 ghost1 doneRev rest := by
            refine ⟨?_, ?_, hdone_clean1, ?_, ?_⟩
            · refine ⟨fun c1 hc1 => ?_, fun l r hm => ?_⟩
              · have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) hc1; dsimp only [pieceHiIdx] at this; omega
                have hpc1 := hpv.wf (.reg c1) (by simp [hc1])
                rw [(hloc1 c1 (hchild_not_c c1 hpc1 hne)).1]; exact hzg.done_ghost.1 c1 hc1
              · have h0 := hzg.done_ghost.2 l r hm
                have hlt := hdone_lt_c (.unreg l r) hm; dsimp only [pieceHiIdx] at hlt
                refine ⟨fun k hk hk1 hk2 => ?_, hX_loc1.2.2.2 ▸ h0.2.1, ?_⟩
                · have hne : (ONH.childOrder X)[k]'hk ≠ c := fun heq => by
                    have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm); omega
                  have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                  rw [(hloc1 _ (hchild_not_c _ hpk hne)).2.2.1]; exact h0.1 k hk hk1 hk2
                · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                  exact ⟨x, hx1, hx2, hX_loc1.2.2.2 ▸ (htent1_le x).trans hx3⟩
            · intro c1 hc1 sl ex ps hs
              have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) hc1; dsimp only [pieceHiIdx] at this; omega
              have hpc1 := hpv.wf (.reg c1) (by simp [hc1])
              have hloc_c1 := hloc1 c1 (hchild_not_c c1 hpc1 hne)
              rw [hloc_c1.1] at hs; rw [hloc_c1.2.1]; exact hzg.done_align c1 hc1 sl ex ps hs
            · intro c1 hc1
              have hne : c1 ≠ c := fun h => by subst c1; have := hrest_gt_c (.reg c) hc1; dsimp only [pieceLoIdx] at this; omega
              have hpc1 := hpv.wf (.reg c1) (by simp [hc1])
              have hloc_c1 := hloc1 c1 (hchild_not_c c1 hpc1 hne)
              rcases hzg.todo_reg c1 (List.mem_cons_of_mem _ hc1) with ⟨sl, ex, ps, hs, h1, h2, h3, h4⟩ | ⟨hu, x, hax, z0, htz, h1, h2, h3⟩
              · exact Or.inl ⟨sl, ex, ps, hloc_c1.1.trans hs, h1, h2, hloc_c1.2.1 ▸ h3, h4⟩
              · right
                have hge_u := htent1_ge_u x u' (htz ▸ WithTop.coe_le_coe.mpr h1) (le_refl u')
                have hle_z := (htent1_le x).trans (le_of_eq htz)
                cases htx : st1.tent x with
                | top => rw [htx] at hle_z; exact absurd hle_z (by simp)
                | coe z' =>
                  rw [htx] at hge_u hle_z
                  have hz1 : u' ≤ z' := WithTop.coe_le_coe.mp hge_u
                  have hz2 : z' ≤ z0 := WithTop.coe_le_coe.mp hle_z
                  exact ⟨hloc_c1.1.trans hu, x, hax, z', htx, hz1, by linarith, (WithTop.coe_le_coe.mpr hz2).trans h3⟩
            · intro l r hm
              have h0 := hzg.todo_unreg l r (List.mem_cons_of_mem _ hm)
              have hgt := hrest_gt_c (.unreg l r) hm; dsimp only [pieceLoIdx] at hgt
              refine ⟨fun k hk hk1 hk2 => ?_, hX_loc1.2.2.2 ▸ h0.2.1, ?_⟩
              · have hne : (ONH.childOrder X)[k]'hk ≠ c := fun heq => by
                  have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm); omega
                have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                rw [(hloc1 _ (hchild_not_c _ hpk hne)).2.2.1]; exact h0.1 k hk hk1 hk2
              · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                exact ⟨x, hx1, hx2, hX_loc1.2.2.2 ▸ (htent1_le x).trans hx3⟩
          obtain ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, h3, h4, h5, h5c, h6, h7, h8, h9, h9b, h10, h11, h12, h13, h14, h15, hpot⟩ :=
            ih doneRev rest cuts1 st1 ghost1 onStack hmeas_rest hinv1 hg1 hstack hstack_strict
              hclip1_todo hclip1_all ⟨by rw [hX_loc1.1]; exact hX_not.1, by rw [hX_loc1.1]; exact hX_not.2⟩ hclean1 hpv1 hzg1 hf1 hlife1 hbefore1 havail1 hcap hdone1
          have hpot_c_ge : evalC0 ≤ piecePotBefore ONH st ghost X slotLo cl (.reg c) := by
            unfold piecePotBefore; dsimp only
            rcases hzg_c with ⟨sl0, ex0, ps0, hs0, hge0, _⟩ | ⟨hu, _⟩
            · rw [hs0]
              have h1 : (1 : ℝ) ≤ (remVisits slotLo ex0 (ONH.nu X) cl : ℝ) := by
                exact_mod_cast remVisits_pos hge0 cl
              nlinarith [hC0_pos]
            · rw [hu]
              have h1 : 0 ≤ ONH.S c / ONH.nu X := div_nonneg (ONH.S_nonneg c) (le_of_lt hnuX)
              nlinarith [hC0_pos]
          refine ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, Finset.Subset.trans hcuts1_sub h3, ?_, ?_, h5c, ?_,
            fun y => (h7 y).trans (htent1_le y), fun y d hy => h8 y d (hem_mon1 y d hy),
            fun w hw => h9 w (hret_mon1 w hw), fun w hw => h9b w (hunop_mon1 w hw),
            fun y t' hy ht' => h10 y t' (htent1_ge_u y t' hy ht') ht',
            extDecrease_trans (extDecrease_of_anc hX_anc_c (le_refl u') hext1) h11 (le_refl u'),
            h12, h13, h14, h15, ?_⟩
          · intro k hk
            rcases h4 k hk with hm1 | hX
            · rcases hcuts1_new k hm1 with hm0 | ⟨hk1, hk2⟩
              · exact Or.inl hm0
              · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr hX
          · intro w hw
            have hnot_c : ¬ ONH.forest.IsAncestor c w := fun hcw => by
              rcases hw with hnotX | rfl
              · exact hnotX (ONH.forest.isAncestor_trans hX_anc_c hcw)
              · exact hX_not_anc_c hcw
            have ⟨ha, hb, hc, hd⟩ := h5 w hw
            have ⟨ha1, hb1, hc1, hd1⟩ := hloc1 w hnot_c
            exact ⟨ha.trans ha1, hb.trans hb1, hc.trans hc1, fun hwX => (hd hwX).trans hd1⟩
          · intro y hy
            have hnot_c : ¬ ONH.forest.IsAncestor c (ONH.leaf y) := fun h => hy (ONH.forest.isAncestor_trans hX_anc_c h)
            exact (h6 y hy).trans (hem_out1 y hnot_c)
          · rw [hdone_pot_eq, hrest_pot_eq] at hpot
            simp only [List.map_cons, List.sum_cons]
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            push_cast
            linarith only [hpot, hcost1, hpot_c_ge, hC0_val, hκ]
        | live sl1 ex1 ps1 =>
          have hdone1 : ProtectedDone H ONH st1 X v' (.reg c :: doneRev) := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hsem_c.2
            · exact hdone_base q hq
          have ⟨hv_ex1, hv_cap1, hsl_ex1, hsl_cap1, hres1, hsl_le_v1, hv_lt1, hex_live1, hex_open1, hpa1⟩ := hlive_c1 sl1 ex1 ps1 hsc1
          have hpv1 : PiecesValid ONH X cuts1 st1 ((.reg c :: doneRev).reverse ++ rest) := by
            have hlist_eq : (.reg c :: doneRev).reverse ++ rest = doneRev.reverse ++ (.reg c :: rest) := by simp
            rw [hlist_eq]
            refine ⟨hpv.wf, hpv_ord, ?_, ?_, ?_⟩
            · intro l r hm
              have hq_or : EvalPiece.unreg l r ∈ doneRev ∨ EvalPiece.unreg l r ∈ rest := by
                simp only [List.mem_append, List.mem_cons, List.mem_reverse, reduceCtorEq, false_or] at hm; exact hm
              have h0 := hpv.unreg_exact l r hm
              refine ⟨exactInterval_of_cuts_inside_disjoint h0.1 hcuts1_sub hcuts1_new (hcuts1_disj_other (.unreg l r) hq_or),
                fun k hk hk1 hk2 => ?_⟩
              have hne : (ONH.childOrder X)[k]'hk ≠ c := by
                intro heq
                have hk_eq : k = (ONH.childOrder X).idxOf c :=
                  (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm)
                rcases hq_or with h | h
                · have := hdone_lt_c (.unreg l r) h; dsimp only [pieceHiIdx] at this; omega
                · have := hrest_gt_c (.unreg l r) h; dsimp only [pieceLoIdx] at this; omega
              have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
              rw [(hloc1 _ (hchild_not_c _ hpk hne)).1]; exact h0.2 k hk hk1 hk2
            · intro c1 hm hc1u
              by_cases heq : c1 = c
              · subst c1; rw [hsc1] at hc1u; cases hc1u
              · have hq_or : EvalPiece.reg c1 ∈ doneRev ∨ EvalPiece.reg c1 ∈ rest := by
                  simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hm
                  rcases hm with h1 | (h2 | h3)
                  · exact Or.inl h1
                  · cases h2; exact absurd rfl heq
                  · exact Or.inr h3
                have hpc1 := hpv.wf (.reg c1) hm
                rw [(hloc1 c1 (hchild_not_c c1 hpc1 heq)).1] at hc1u
                exact exactInterval_of_cuts_inside_disjoint (hpv.reg_exact c1 hm hc1u)
                  hcuts1_sub hcuts1_new (hcuts1_disj_other (.reg c1) hq_or)
            · intro c1 hpc1
              by_cases heq : c1 = c
              · subst c1; exact Or.inr (Or.inl (by simp))
              · rw [(hloc1 c1 (hchild_not_c c1 hpc1 heq)).1]; exact hpv.cover c1 hpc1
          have hzg1 : ZipperGhost ONH X slotLo b u' v' cap' st1 ghost1 (.reg c :: doneRev) rest := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · refine ⟨fun c1 hc1 => ?_, fun l r hm => ?_⟩
              · rcases List.mem_cons.mp hc1 with heq | htl
                · cases heq; exact ⟨sl1, ex1, ps1, hsc1, by linarith⟩
                · have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) htl; dsimp only [pieceHiIdx] at this; omega
                  have hpc1 := hpv.wf (.reg c1) (by simp [htl])
                  rw [(hloc1 c1 (hchild_not_c c1 hpc1 hne)).1]; exact hzg.done_ghost.1 c1 htl
              · have htl : EvalPiece.unreg l r ∈ doneRev := by simpa using hm
                have h0 := hzg.done_ghost.2 l r htl
                have hlt := hdone_lt_c (.unreg l r) htl; dsimp only [pieceHiIdx] at hlt
                refine ⟨fun k hk hk1 hk2 => ?_, hX_loc1.2.2.2 ▸ h0.2.1, ?_⟩
                · have hne : (ONH.childOrder X)[k]'hk ≠ c := fun heq => by
                    have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm); omega
                  have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                  rw [(hloc1 _ (hchild_not_c _ hpk hne)).2.2.1]; exact h0.1 k hk hk1 hk2
                · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                  exact ⟨x, hx1, hx2, hX_loc1.2.2.2 ▸ (htent1_le x).trans hx3⟩
            · intro c1 hc1 sl ex ps hs
              rcases List.mem_cons.mp hc1 with heq | htl
              · cases heq; rw [hsc1] at hs; cases hs; exact ⟨hpa1, hres1, hv_cap1, hsl_le_v1, hv_lt1, hv_ex1⟩
              · have hne : c1 ≠ c := fun h => by subst c1; have := hdone_lt_c (.reg c) htl; dsimp only [pieceHiIdx] at this; omega
                have hpc1 := hpv.wf (.reg c1) (by simp [htl])
                have hloc_c1 := hloc1 c1 (hchild_not_c c1 hpc1 hne)
                rw [hloc_c1.1] at hs; rw [hloc_c1.2.1]; exact hzg.done_align c1 htl sl ex ps hs
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | htl
              · exact hclean_c1
              · exact hdone_clean1 q htl
            · intro c1 hc1
              have hne : c1 ≠ c := fun h => by subst c1; have := hrest_gt_c (.reg c) hc1; dsimp only [pieceLoIdx] at this; omega
              have hpc1 := hpv.wf (.reg c1) (by simp [hc1])
              have hloc_c1 := hloc1 c1 (hchild_not_c c1 hpc1 hne)
              rcases hzg.todo_reg c1 (List.mem_cons_of_mem _ hc1) with ⟨sl, ex, ps, hs, h1, h2, h3, h4⟩ | ⟨hu, x, hax, z0, htz, h1, h2, h3⟩
              · exact Or.inl ⟨sl, ex, ps, hloc_c1.1.trans hs, h1, h2, hloc_c1.2.1 ▸ h3, h4⟩
              · right
                have hge_u := htent1_ge_u x u' (htz ▸ WithTop.coe_le_coe.mpr h1) (le_refl u')
                have hle_z := (htent1_le x).trans (le_of_eq htz)
                cases htx : st1.tent x with
                | top => rw [htx] at hle_z; exact absurd hle_z (by simp)
                | coe z' =>
                  rw [htx] at hge_u hle_z
                  have hz1 : u' ≤ z' := WithTop.coe_le_coe.mp hge_u
                  have hz2 : z' ≤ z0 := WithTop.coe_le_coe.mp hle_z
                  exact ⟨hloc_c1.1.trans hu, x, hax, z', htx, hz1, by linarith, (WithTop.coe_le_coe.mpr hz2).trans h3⟩
            · intro l r hm
              have h0 := hzg.todo_unreg l r (List.mem_cons_of_mem _ hm)
              have hgt := hrest_gt_c (.unreg l r) hm; dsimp only [pieceLoIdx] at hgt
              refine ⟨fun k hk hk1 hk2 => ?_, hX_loc1.2.2.2 ▸ h0.2.1, ?_⟩
              · have hne : (ONH.childOrder X)[k]'hk ≠ c := fun heq => by
                  have := (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (heq.trans hget_c.symm); omega
                have hpk := (ONH.childOrder_mem X _).mp (List.getElem_mem hk)
                rw [(hloc1 _ (hchild_not_c _ hpk hne)).2.2.1]; exact h0.1 k hk hk1 hk2
              · obtain ⟨x, hx1, hx2, hx3⟩ := h0.2.2
                exact ⟨x, hx1, hx2, hX_loc1.2.2.2 ▸ (htent1_le x).trans hx3⟩
          obtain ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, h3, h4, h5, h5c, h6, h7, h8, h9, h9b, h10, h11, h12, h13, h14, h15, hpot⟩ :=
            ih (.reg c :: doneRev) rest cuts1 st1 ghost1 onStack hmeas_rest hinv1 hg1 hstack hstack_strict
              hclip1_todo hclip1_all ⟨by rw [hX_loc1.1]; exact hX_not.1, by rw [hX_loc1.1]; exact hX_not.2⟩ hclean1 hpv1 hzg1 hf1 hlife1 hbefore1 havail1 hcap hdone1
          have hdrop_c : piecePotAfter ONH st1 ghost1 X slotLo cl (.reg c) + evalC0 ≤
              piecePotBefore ONH st ghost X slotLo cl (.reg c) := by
            unfold piecePotAfter piecePotBefore; dsimp only
            rw [hsc1]
            rcases hzg_c with ⟨sl0, ex0, ps0, hs0, hge0, _⟩ | ⟨hu, _⟩
            · rw [hs0]
              have hex_eq : ex1 = ex0 := hex_live1 sl0 ex0 ps0 hs0
              rw [hex_eq]
              have hpos : 1 ≤ remVisits slotLo ex0 (ONH.nu X) cl := remVisits_pos hge0 cl
              have hsub : ((remVisits slotLo ex0 (ONH.nu X) cl - 1 : ℕ) : ℝ) + 1 =
                  (remVisits slotLo ex0 (ONH.nu X) cl : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
              nlinarith [hC0_pos]
            · rw [hu]
              have hex_lt : ex1 < v' + ONH.S c := hex_open1 hu
              have hge_sl : slotLo ≤ ex1 := by linarith
              have hrv := remVisits_le_real hnuX hge_sl cl
              have hdiv : (ex1 - slotLo) / ONH.nu X ≤ 1 + ONH.S c / ONH.nu X := by
                rw [div_le_iff₀ hnuX]
                have heq : (1 + ONH.S c / ONH.nu X) * ONH.nu X = ONH.nu X + ONH.S c := by field_simp [ne_of_gt hnuX]
                linarith
              have hpos : 1 ≤ remVisits slotLo ex1 (ONH.nu X) cl := remVisits_pos hge_sl cl
              have hsub : ((remVisits slotLo ex1 (ONH.nu X) cl - 1 : ℕ) : ℝ) + 1 =
                  (remVisits slotLo ex1 (ONH.nu X) cl : ℝ) := by exact_mod_cast Nat.sub_add_cancel hpos
              nlinarith [hC0_pos]
          refine ⟨cuts', ghost', hfF, hlifeF, hbeforeF, h1, h2, Finset.Subset.trans hcuts1_sub h3, ?_, ?_, h5c, ?_,
            fun y => (h7 y).trans (htent1_le y), fun y d hy => h8 y d (hem_mon1 y d hy),
            fun w hw => h9 w (hret_mon1 w hw), fun w hw => h9b w (hunop_mon1 w hw),
            fun y t' hy ht' => h10 y t' (htent1_ge_u y t' hy ht') ht',
            extDecrease_trans (extDecrease_of_anc hX_anc_c (le_refl u') hext1) h11 (le_refl u'),
            h12, h13, h14, h15, ?_⟩
          · intro k hk
            rcases h4 k hk with hm1 | hX
            · rcases hcuts1_new k hm1 with hm0 | ⟨hk1, hk2⟩
              · exact Or.inl hm0
              · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inr hX
          · intro w hw
            have hnot_c : ¬ ONH.forest.IsAncestor c w := fun hcw => by
              rcases hw with hnotX | rfl
              · exact hnotX (ONH.forest.isAncestor_trans hX_anc_c hcw)
              · exact hX_not_anc_c hcw
            have ⟨ha, hb, hc, hd⟩ := h5 w hw
            have ⟨ha1, hb1, hc1, hd1⟩ := hloc1 w hnot_c
            exact ⟨ha.trans ha1, hb.trans hb1, hc.trans hc1, fun hwX => (hd hwX).trans hd1⟩
          · intro y hy
            have hnot_c : ¬ ONH.forest.IsAncestor c (ONH.leaf y) := fun h => hy (ONH.forest.isAncestor_trans hX_anc_c h)
            exact (h6 y hy).trans (hem_out1 y hnot_c)
          · simp only [List.map_cons, List.sum_cons] at hpot ⊢
            rw [hdone_pot_eq, hrest_pot_eq] at hpot
            have hC0_val : evalC0 = 20000 * (treeQueryOverhead : ℝ) := rfl
            have hκ : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
            push_cast
            linarith only [hpot, hcost1, hdrop_c, hC0_val, hκ]



theorem scanZipper_protected {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (H : SeededOrderedHierarchy D)
    (aux : EvalAux ONH) (env : ClipEnv ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (hXI : ONH.isInternal X = true)
    (hvc : VisitChildSpec ONH env X visitChild)
    (hvcf : VisitChildFeasSpec ONH H.sources env X visitChild)
    (hvcp : VisitChildProtectedSpec ONH H env X visitChild)
    (slotLo b u' v' : ℝ) (cap' : WithTop ℝ) (cl : Bool)
    (hb_eq : b = slotLo + ONH.nu X) (hsu : slotLo ≤ u') (huv : u' < v') (hvb : v' ≤ b)
    (hw_child : ValidWindow env v' cap' (some b)) :
    ∀ (fuel : ℕ) (doneRev todo : List (EvalPiece ONH.K))
      (cuts : Finset ℕ) (st : EvalState ONH hN) (ghost : GhostState ONH)
      (onStack : Fin ONH.K → Prop) [DecidablePred onStack],
      zipperMeasure todo < fuel →
      StructInv ONH cuts st onStack →
      GhostInv ONH st ghost onStack →
      (∀ A, ONH.forest.IsAncestor A X → onStack A) →
      (∀ w, ONH.forest.IsAncestor X w → w ≠ X → ¬ onStack w) →
      (∀ q ∈ todo, ∀ w cPt, pieceAnc ONH X q w →
        ghost.clipPt w = some cPt → ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo) →
      (∀ w cPt, ONH.forest.IsAncestor X w → w ≠ X → ghost.clipPt w = some cPt →
        ∀ lo hi, env.cell = some (lo, hi) → cPt ≤ lo ∨ (v' = hi ∧ cPt = hi)) →
      (st.status X ≠ .unopened ∧ st.status X ≠ .retired) →
      CleanBefore st X u' →
      PiecesValid ONH X cuts st (doneRev.reverse ++ todo) →
      ZipperGhost ONH X slotLo b u' v' cap' st ghost doneRev todo →
      FeasInv ONH H.sources st →
      ProtectedLifecycle H ONH st →
      ProtectedBefore H ONH st X u' →
      (∀ y, H.Protected y → ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) < (v' : WithTop ℝ) → st.emitted y = ⊤ → Nonempty (AvailableSuffix H st X y)) →
      (∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
        targetDist phys H.sources (D.proj y) ≤ cap') →
      ProtectedDone H ONH st X v' doneRev →
      let res := (scanZipper aux visitChild X b u' v' cap' fuel doneRev todo st).val
      ProtectedLifecycle H ONH res.2 ∧ ProtectedBefore H ONH res.2 X v' := by
  intro fuel doneRev todo cuts st ghost onStack _ hmeas hinv hg hstack hstack_strict
    hclip_todo hclip_all hX_not hclean hpv hzg hf hlife hbefore havail hcap hdone
  obtain ⟨cuts', ghost', hf', hlife', hbefore', _⟩ :=
    scanZipper_struct_cost_protected H aux env visitChild X hXI hvc hvcf hvcp
      slotLo b u' v' cap' cl hb_eq hsu huv hvb hw_child
      fuel doneRev todo cuts st ghost onStack hmeas hinv hg hstack hstack_strict
      hclip_todo hclip_all hX_not hclean hpv hzg hf hlife hbefore havail hcap hdone
  exact ⟨hlife', hbefore'⟩

end SSSP.Evaluation
