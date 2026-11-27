import SSSP.Evaluation.Hierarchy
import SSSP.Evaluation.Normalization
import SSSP.Evaluation.ChildOrder
import SSSP.Primitives.TreeQueries
import SSSP.Primitives.SplitFindmin
import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Slot Evaluator Core Definitions, Origin Alignment, and Algorithm 2 (Sections 4.3 & 7.4)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-! ## Section 1: Public Output Type, Initial Offer Reduction, and SFM Cost Bounds -/

/-- Output of hierarchy evaluation: emitted value (at most once per state, `⊤` if never emitted)
and final tentative value at each state. -/
structure EvalOutput {phys : Multigraph} (D : StateGraph phys) where
  emitted : Fin D.N → WithTop ℝ
  tent : Fin D.N → WithTop ℝ

/-- Reduce a list of `Q` initial offers `(x, v)` to the minimum initial offer per state
in `O(N + Q)` operations. -/
noncomputable def reduceInitOffers {phys : Multigraph} (D : StateGraph phys)
    (initList : List (Fin D.N × ℝ)) : Comp (Fin D.N → WithTop ℝ) :=
  Comp.bind (Comp.emitN .arrayWrite D.N (fun _ : Fin D.N => (⊤ : WithTop ℝ))) fun arr0 =>
    Comp.foldlM
      (fun (arr : Fin D.N → WithTop ℝ) (item : Fin D.N × ℝ) =>
        Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
        Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
          Comp.emit .arrayWrite (Function.update arr item.1 m))
      arr0 initList

theorem reduceInitOffers_spec {phys : Multigraph} (D : StateGraph phys)
    (initList : List (Fin D.N × ℝ)) :
    let res := (reduceInitOffers D initList).val
    (∀ (x : Fin D.N) (v : ℝ), (x, v) ∈ initList → res x ≤ (v : WithTop ℝ)) ∧
    (∀ (x : Fin D.N) (c : WithTop ℝ),
      (∀ (v : ℝ), (x, v) ∈ initList → c ≤ (v : WithTop ℝ)) → c ≤ res x) ∧
    (reduceInitOffers D initList).cost ≤ D.N + 10 * initList.length + 1 := by
  let step : (Fin D.N → WithTop ℝ) → Fin D.N × ℝ → Comp (Fin D.N → WithTop ℝ) :=
    fun arr item =>
      Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
      Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
        Comp.emit .arrayWrite (Function.update arr item.1 m)
  have hfold : ∀ (ls : List (Fin D.N × ℝ)) (arr : Fin D.N → WithTop ℝ),
      let r := (Comp.foldlM step arr ls).val
      (∀ x, r x ≤ arr x) ∧
      (∀ x v, (x, v) ∈ ls → r x ≤ (v : WithTop ℝ)) ∧
      (∀ x c, c ≤ arr x → (∀ v, (x, v) ∈ ls → c ≤ (v : WithTop ℝ)) → c ≤ r x) ∧
      (Comp.foldlM step arr ls).cost = 10 * ls.length + 1 := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      rw [Fold.nil_val]
      exact ⟨fun _ => le_refl _, (fun _ _ h => by cases h), fun _ _ h _ => h, by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr hd.1 (min (arr hd.1) (hd.2 : WithTop ℝ)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      have hsc : (step arr hd).cost = 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost]
      have hrec := ih (step arr hd).val
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.length_cons]
      refine ⟨?_, ?_, ?_, by omega⟩
      · intro x
        refine (hrec.1 x).trans ?_
        rw [hsv]
        by_cases hx : x = hd.1
        · subst hx; rw [Function.update_self]; exact min_le_left _ _
        · rw [Function.update_of_ne hx]
      · intro x v hmem
        rcases List.mem_cons.mp hmem with h | htl
        · cases h
          refine (hrec.1 x).trans ?_
          rw [hsv, Function.update_self]; exact min_le_right _ _
        · exact hrec.2.1 x v htl
      · intro x c hca hcls
        apply hrec.2.2.1 x c
        · rw [hsv]
          by_cases hx : x = hd.1
          · subst hx; rw [Function.update_self]
            exact le_min hca (hcls hd.2 (List.mem_cons_self ..))
          · rw [Function.update_of_ne hx]; exact hca
        · intro v hv; exact hcls v (List.mem_cons_of_mem _ hv)
  have hf := hfold initList (fun _ => ⊤)
  unfold reduceInitOffers
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hf.2.1, fun x c hc => hf.2.2.1 x c le_top hc, ?_⟩
  change D.N + (Comp.foldlM step (fun _ => ⊤) initList).cost ≤ _
  omega

/-- Public constant bounds for `splitFindminSFM` operations. -/
theorem sfm_decCost_le : splitFindminSFM.decCost ≤ 5000 := by
  change 25 + (25 + 18 + 18 + 2 + 2) + 18 + (3 + max 2 2) + 2 ≤ 5000
  omega

theorem sfm_findCost_le : splitFindminSFM.findCost ≤ 5000 := by
  change 4 + max (3 + max 2 2) 2 ≤ 5000
  omega

theorem sfm_budget_le {k : ℕ} (hk : 1 ≤ k) :
    ((k * splitFindminSFM.budgetPerElem k : ℕ) : ℝ) ≤ 5000 * (k : ℝ) * tau k := by
  have hbud_eq : splitFindminSFM.budgetPerElem k =
      ((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
       (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80) +
      80 * Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) := by
    simp only [splitFindminSFM, blocked1SFM, blockedSFM, dyadicSFM, specDyadicSFM]
    ring
  have hconst_nat : (400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
      (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 ≤ 4000 := by
    simp only [blocked1SFM, blockedSplitOverhead, blockedSFM, dyadicSFM, specDyadicSFM]
    norm_num
  have hbs1 : sfmBlockSize k ≤ L k := by
    unfold sfmBlockSize L
    exact max_le (L_ge_two k hk) (Nat.clog_mono_right 2 (by omega))
  have hclog_nat : Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) ≤
      Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) := by
    apply Nat.clog_mono_right 2
    have h2 : Nat.clog 2 (sfmBlockSize k + 1) ≤ Nat.clog 2 (L k + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have heq : sfmBlockSize (sfmBlockSize k) = max 2 (Nat.clog 2 (sfmBlockSize k + 1)) := rfl
    rw [heq]
    exact max_le (by omega) (by omega)
  have hclog_R : (Nat.clog 2 (sfmBlockSize (sfmBlockSize k)) : ℝ) ≤ 10 * tau k :=
    le_trans (by exact_mod_cast hclog_nat) (clog_clog_L_le_tau k)
  have hconst_R : (((400 + blocked1SFM.findCost + blockedSplitOverhead blocked1SFM) +
      (400 + dyadicSFM.findCost + blockedSplitOverhead dyadicSFM) + 80 : ℕ) : ℝ) ≤ 4000 := by
    exact_mod_cast hconst_nat
  have htau2 : (2 : ℝ) ≤ tau k := tau_ge_two k
  have hper : (splitFindminSFM.budgetPerElem k : ℝ) ≤ 5000 * tau k := by
    rw [hbud_eq]; push_cast at hconst_R ⊢; linarith
  push_cast
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-! ## Section 2: Precomputed Auxiliary Arrays and Pettie–Ramachandran Slot Origin Alignment -/

/-- Auxiliary `O(1)`-lookup tables built once from `OrderedNormalizedHierarchy D` in `O(K)` ops. -/
structure EvalAux {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) where
  hIdx : TreeQueryIndex ONH.forest
  childArr : Fin ONH.K → ℕ → Option (Fin ONH.K)
  childLen : Fin ONH.K → ℕ
  childIdx : Fin ONH.K → ℕ
  childArr_spec : ∀ (X : Fin ONH.K) (t : ℕ) (ht : t < (ONH.childOrder X).length),
    childArr X t = some ((ONH.childOrder X)[t]'ht)
  childLen_spec : ∀ X : Fin ONH.K, childLen X = (ONH.childOrder X).length
  childIdx_spec : ∀ (X c : Fin ONH.K), ONH.forest.parent c = some X →
    childIdx c = (ONH.childOrder X).idxOf c

/-- Build child lookup table and child-rank array for one node's child list. -/
def buildChildTablesOne {K : ℕ} (idx : ℕ)
    (tbl : ℕ → Option (Fin K)) (posMap : Fin K → ℕ) :
    List (Fin K) → Comp ((ℕ → Option (Fin K)) × (Fin K → ℕ))
  | [] => Comp.pure (tbl, posMap)
  | c :: rest =>
    Comp.bind (Comp.emitN .arrayWrite 2 (Function.update tbl idx (some c), Function.update posMap c idx)) fun st =>
      buildChildTablesOne (idx + 1) st.1 st.2 rest

theorem buildChildTablesOne_spec {K : ℕ} :
    ∀ (cs : List (Fin K)) (idx : ℕ) (tbl : ℕ → Option (Fin K)) (posMap : Fin K → ℕ),
      cs.Nodup →
      let r := (buildChildTablesOne idx tbl posMap cs).val
      (∀ (j : ℕ) (hj : j < cs.length), r.1 (idx + j) = some (cs[j]'hj)) ∧
      (∀ i < idx, r.1 i = tbl i) ∧
      (∀ (j : ℕ) (hj : j < cs.length), r.2 (cs[j]'hj) = idx + j) ∧
      (∀ c ∉ cs, r.2 c = posMap c) ∧
      (buildChildTablesOne idx tbl posMap cs).cost = 2 * cs.length := by
  intro cs
  induction cs with
  | nil =>
    intro idx tbl posMap _
    exact ⟨(fun _ hj => by cases hj), fun _ _ => rfl, (fun _ hj => by cases hj),
      fun _ _ => rfl, by simp [buildChildTablesOne]⟩
  | cons c rest ih =>
    intro idx tbl posMap hnd
    obtain ⟨hc_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrec := ih (idx + 1) (Function.update tbl idx (some c)) (Function.update posMap c idx) hrest_nd
    simp only [buildChildTablesOne, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
      List.length_cons]
    refine ⟨?_, ?_, ?_, ?_, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [add_zero, List.getElem_cons_zero]
        rw [hrec.2.1 idx (by omega), Function.update_self]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have h := hrec.1 j' (by omega)
        have heq : idx + 1 + j' = idx + (j' + 1) := by omega
        rwa [heq] at h
    · intro i hi
      rw [hrec.2.1 i (by omega), Function.update_of_ne (by omega)]
    · intro j hj
      cases j with
      | zero =>
        simp only [add_zero, List.getElem_cons_zero]
        rw [hrec.2.2.2.1 c hc_not, Function.update_self]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have h := hrec.2.2.1 j' (by omega)
        have heq : idx + 1 + j' = idx + (j' + 1) := by omega
        rwa [heq] at h
    · intro u hu
      have huc : u ≠ c := fun h => hu (h ▸ List.mem_cons_self ..)
      have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hrec.2.2.2.1 u hur, Function.update_of_ne huc]

/-- Raw child-table fold for `buildEvalAux`. -/
def buildChildTablesAll {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) :
    Comp ((Fin ONH.K → ℕ → Option (Fin ONH.K)) × (Fin ONH.K → ℕ) × (Fin ONH.K → ℕ)) :=
  Comp.foldlM
    (fun (st : (Fin ONH.K → ℕ → Option (Fin ONH.K)) × (Fin ONH.K → ℕ) × (Fin ONH.K → ℕ))
         (X : Fin ONH.K) =>
      Comp.bind (buildChildTablesOne 0 (fun _ => none) st.2.2 (ONH.childOrder X)) fun r =>
        Comp.emitN .arrayWrite 2
          (Function.update st.1 X r.1, Function.update st.2.1 X (ONH.childOrder X).length, r.2))
    (fun _ _ => none, fun _ => 0, fun _ => 0)
    (List.finRange ONH.K)

theorem buildChildTablesAll_spec {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) :
    let res := (buildChildTablesAll ONH).val
    (∀ (X : Fin ONH.K) (t : ℕ) (ht : t < (ONH.childOrder X).length),
      res.1 X t = some ((ONH.childOrder X)[t]'ht)) ∧
    (∀ X : Fin ONH.K, res.2.1 X = (ONH.childOrder X).length) ∧
    (∀ (X c : Fin ONH.K), ONH.forest.parent c = some X →
      res.2.2 c = (ONH.childOrder X).idxOf c) ∧
    (buildChildTablesAll ONH).cost ≤ 9 * ONH.K + 1 := by
  let step := fun (st : (Fin ONH.K → ℕ → Option (Fin ONH.K)) × (Fin ONH.K → ℕ) × (Fin ONH.K → ℕ))
      (X : Fin ONH.K) =>
    Comp.bind (buildChildTablesOne 0 (fun _ => none) st.2.2 (ONH.childOrder X)) fun r =>
      Comp.emitN .arrayWrite 2
        (Function.update st.1 X r.1, Function.update st.2.1 X (ONH.childOrder X).length, r.2)
  have hfold : ∀ (Xs : List (Fin ONH.K))
      (st : (Fin ONH.K → ℕ → Option (Fin ONH.K)) × (Fin ONH.K → ℕ) × (Fin ONH.K → ℕ)),
      Xs.Nodup →
      let out := (Comp.foldlM step st Xs).val
      (∀ X ∈ Xs, ∀ t (ht : t < (ONH.childOrder X).length), out.1 X t = some ((ONH.childOrder X)[t]'ht)) ∧
      (∀ X ∉ Xs, out.1 X = st.1 X) ∧
      (∀ X ∈ Xs, out.2.1 X = (ONH.childOrder X).length) ∧
      (∀ X ∉ Xs, out.2.1 X = st.2.1 X) ∧
      (∀ X ∈ Xs, ∀ c, ONH.forest.parent c = some X → out.2.2 c = (ONH.childOrder X).idxOf c) ∧
      (∀ c, (∀ X ∈ Xs, ONH.forest.parent c ≠ some X) → out.2.2 c = st.2.2 c) ∧
      (Comp.foldlM step st Xs).cost = (Xs.map fun X => 2 * (ONH.childOrder X).length + 2).sum + 5 * Xs.length + 1 := by
    intro Xs
    induction Xs with
    | nil =>
      intro st _
      rw [Fold.nil_val]
      exact ⟨(fun _ h => by cases h), fun _ _ => rfl, (fun _ h => by cases h), fun _ _ => rfl,
        (fun _ h => by cases h), fun _ _ => rfl, by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]⟩
    | cons Y rest ih =>
      intro st hnd
      obtain ⟨hY_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hb := buildChildTablesOne_spec (ONH.childOrder Y) 0 (fun _ => none) st.2.2 (ONH.childOrder_nodup Y)
      have hrec := ih (step st Y).val hrest_nd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons, List.length_cons]
      have hsc : (step st Y).cost = 2 * (ONH.childOrder Y).length + 2 := by
        simp only [step, Comp.bind_cost', Comp.emitN_cost, hb.2.2.2.2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · intro X hX t ht
        rcases List.mem_cons.mp hX with rfl | hr
        · rw [hrec.2.1 X hY_not]; simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_self]
          simpa using hb.1 t ht
        · exact hrec.1 X hr t ht
      · intro X hX
        have hXY : X ≠ Y := fun h => hX (h ▸ List.mem_cons_self ..)
        rw [hrec.2.1 X (fun h => hX (List.mem_cons_of_mem _ h))]
        simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_of_ne hXY]
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hr
        · rw [hrec.2.2.2.1 X hY_not]; simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_self]
        · exact hrec.2.2.1 X hr
      · intro X hX
        have hXY : X ≠ Y := fun h => hX (h ▸ List.mem_cons_self ..)
        rw [hrec.2.2.2.1 X (fun h => hX (List.mem_cons_of_mem _ h))]
        simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_of_ne hXY]
      · intro X hX c hpc
        rcases List.mem_cons.mp hX with rfl | hr
        · have hnot_rest : ∀ Z ∈ rest, ONH.forest.parent c ≠ some Z := by
            intro Z hZ hpZ
            rw [hpc] at hpZ
            exact hY_not (Option.some.inj hpZ ▸ hZ)
          rw [hrec.2.2.2.2.2.1 c hnot_rest]
          simp only [step, Comp.bind_val', Comp.emitN_val]
          have hcm : c ∈ ONH.childOrder X := (ONH.childOrder_mem X c).mpr hpc
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hcm
          have hidx : (ONH.childOrder X).idxOf c = j := by
            have hlt := List.idxOf_lt_length_iff.mpr hcm
            exact (List.Nodup.getElem_inj_iff (ONH.childOrder_nodup X)).mp (by rw [List.getElem_idxOf hlt, hjeq])
          rw [hidx, ← hjeq]; simpa using hb.2.2.1 j hj
        · exact hrec.2.2.2.2.1 X hr c hpc
      · intro c hnot
        rw [hrec.2.2.2.2.2.1 c (fun Z hZ => hnot Z (List.mem_cons_of_mem _ hZ))]
        simp only [step, Comp.bind_val', Comp.emitN_val]
        have hc_not_Y : c ∉ ONH.childOrder Y := fun hm =>
          hnot Y (List.mem_cons_self ..) ((ONH.childOrder_mem Y c).mp hm)
        exact hb.2.2.2.1 c hc_not_Y
  have hall := hfold (List.finRange ONH.K) (fun _ _ => none, fun _ => 0, fun _ => 0) (List.nodup_finRange ONH.K)
  have hsum_len : (∑ X : Fin ONH.K, (ONH.childOrder X).length) ≤ ONH.K := by
    have hcard : ∀ X : Fin ONH.K, (ONH.childOrder X).length =
        (Finset.univ.filter fun c : Fin ONH.K => ONH.forest.parent c = some X).card := by
      intro X
      rw [← List.toFinset_card_of_nodup (ONH.childOrder_nodup X)]
      congr 1; ext c; simp [ONH.childOrder_mem]
    simp_rw [hcard]
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ONH.K)) : Set (Fin ONH.K))
        (fun X => Finset.univ.filter fun c : Fin ONH.K => ONH.forest.parent c = some X) := by
      intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2; have hp2 := (Finset.mem_filter.mp h2).2
      rw [hp1] at hp2; exact hne (Option.some.inj hp2)
    rw [← Finset.card_biUnion hpair]
    calc _ ≤ (Finset.univ : Finset (Fin ONH.K)).card := Finset.card_le_univ _
      _ = ONH.K := by simp
  have hlist_sum : ((List.finRange ONH.K).map fun X => 2 * (ONH.childOrder X).length + 2).sum =
      ∑ X : Fin ONH.K, (2 * (ONH.childOrder X).length + 2) := by
    have hfin : (List.finRange ONH.K).toFinset = Finset.univ := by ext x; simp
    rw [← hfin]
    have hgen : ∀ (ls : List (Fin ONH.K)), ls.Nodup →
        (ls.map fun X => 2 * (ONH.childOrder X).length + 2).sum =
          ∑ X ∈ ls.toFinset, (2 * (ONH.childOrder X).length + 2) := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih htl]
    exact hgen _ (List.nodup_finRange ONH.K)
  refine ⟨fun X => hall.1 X (List.mem_finRange X),
    fun X => hall.2.2.1 X (List.mem_finRange X),
    fun X c hpc => hall.2.2.2.2.1 X (List.mem_finRange X) c hpc, ?_⟩
  change (Comp.foldlM step _ (List.finRange ONH.K)).cost ≤ _
  rw [hall.2.2.2.2.2.2, hlist_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [List.length_finRange]
  omega

/-- Pure assembly of `EvalAux ONH`. -/
noncomputable def assembleEvalAux {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) : EvalAux ONH :=
  let hIdx := (buildTreeQueries ONH.forest).val
  let res := (buildChildTablesAll ONH).val
  have h := buildChildTablesAll_spec ONH
  { hIdx := hIdx
    childArr := res.1
    childLen := res.2.1
    childIdx := res.2.2
    childArr_spec := h.1
    childLen_spec := h.2.1
    childIdx_spec := h.2.2.1 }

private def evalAuxBindWith {α β : Type} (c : Comp α)
    (next : (a : α) → a = c.val → Comp β) : Comp β :=
  let rest := next c.val rfl
  ⟨rest.val,c.trace ++ rest.trace⟩

@[simp] private theorem evalAuxBindWith_cost {α β : Type} (c : Comp α)
    (next : (a : α) → a = c.val → Comp β) :
    (evalAuxBindWith c next).cost = c.cost + (next c.val rfl).cost := List.length_append

/-- Actual returned tree and child-table indices are retained in the runtime
auxiliary object. The equality certificate transports only their proofs. -/
noncomputable def buildEvalAux {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) : Comp (EvalAux ONH) :=
  Comp.bind (buildTreeQueries ONH.forest) fun hIdx =>
  evalAuxBindWith (buildChildTablesAll ONH) fun res hres =>
  Comp.pure {
    hIdx := hIdx
    childArr := res.1
    childLen := res.2.1
    childIdx := res.2.2
    childArr_spec := by simpa only [hres] using (buildChildTablesAll_spec ONH).1
    childLen_spec := by simpa only [hres] using (buildChildTablesAll_spec ONH).2.1
    childIdx_spec := by simpa only [hres] using (buildChildTablesAll_spec ONH).2.2.1 }

theorem buildEvalAux_cost_le {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) :
    (buildEvalAux ONH).cost ≤ 1105 * treeQueryOverhead * (ONH.K + 1) := by
  unfold buildEvalAux
  simp only [Comp.bind_cost', evalAuxBindWith_cost, Comp.pure_cost, add_zero]
  have c1 := buildTreeQueries_cost_le ONH.forest
  have c2 := (buildChildTablesAll_spec ONH).2.2.2
  have overhead : 2 ≤ treeQueryOverhead := by norm_num [treeQueryOverhead]
  nlinarith [Nat.mul_le_mul_right (ONH.K+1) overhead]

/-- Step backward from `cur` by `nu_C` using `SignedReal` until `cur.val ≤ D0`. -/
noncomputable def stepOriginBack (D0 nu_C : ℝ) : ℕ → Comp.SignedReal → Comp ℝ
  | 0, cur => Comp.pure cur.val
  | fuel + 1, cur =>
    Comp.bind (Comp.signedLe cur (D0, 0)) fun leD0 =>
      if leD0 then Comp.pure cur.val
      else
        Comp.bind (Comp.signedAdd cur (0, nu_C)) fun nxt =>
          stepOriginBack D0 nu_C fuel nxt

/-- **Pettie–Ramachandran Slot Origin Alignment Rule** (Section 4.3):
- For a root (`parentB = none`), start at `D0`.
- For a child in parent nominal slot `[a_P, b)` (`parentB = some b`):
  - If `D0 + S_C < b`, start at `D0`.
  - Otherwise, start at the largest `b - j * nu_C ≤ D0`, found in `O(1 + S_C / nu_C)` signed-real steps. -/
noncomputable def computeSlotOrigin (D0 S_C nu_C : ℝ) (parentB : Option ℝ) : Comp ℝ :=
  match parentB with
  | none => Comp.pure D0
  | some b =>
    Comp.bind (Comp.realAdd D0 S_C) fun exp =>
    Comp.bind (Comp.realLt exp b) fun ltB =>
      if ltB then Comp.pure D0
      else
        let fuel := Nat.floor (S_C / nu_C) + 2
        stepOriginBack D0 nu_C fuel (b, 0)

theorem computeSlotOrigin_spec (D0 S_C nu_C : ℝ) (parentB : Option ℝ)
    (hnu : 0 < nu_C) (hS : 0 ≤ S_C)
    (hD0_lt : ∀ b, parentB = some b → D0 < b) :
    let orig := (computeSlotOrigin D0 S_C nu_C parentB).val
    orig ≤ D0 ∧ D0 < orig + nu_C ∧
    (∀ b, parentB = some b →
      (D0 + S_C < b ∧ orig = D0) ∨
      (b ≤ D0 + S_C ∧ ∃ j : ℕ, 1 ≤ j ∧ orig = b - (j : ℝ) * nu_C)) ∧
    ((computeSlotOrigin D0 S_C nu_C parentB).cost : ℝ) ≤ 14 + 6 * (S_C / nu_C) := by
  have hstep : ∀ (fuel : ℕ) (cur : Comp.SignedReal),
      cur.val - (fuel : ℝ) * nu_C ≤ D0 →
      ∃ k : ℕ, k ≤ fuel ∧
        (stepOriginBack D0 nu_C fuel cur).val = cur.val - (k : ℝ) * nu_C ∧
        (stepOriginBack D0 nu_C fuel cur).val ≤ D0 ∧
        (∀ k' : ℕ, k' < k → D0 < cur.val - (k' : ℝ) * nu_C) ∧
        (stepOriginBack D0 nu_C fuel cur).cost ≤ 6 * k + 5 := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur hle
      refine ⟨0, le_refl 0, by simp [stepOriginBack], by simpa [stepOriginBack] using hle,
        (fun _ h => by cases h), by simp [stepOriginBack]⟩
    | succ fuel ih =>
      intro cur hle
      simp only [stepOriginBack, Comp.bind_val', Comp.bind_cost', Comp.signedLe_cost,
        Comp.signedAdd_cost, Comp.pure_val, Comp.pure_cost]
      by_cases hcur : cur.val ≤ D0
      · have hdec : (Comp.signedLe cur (D0, 0)).val = true :=
          (Comp.signedLe_val cur (D0, 0)).mpr (by simpa [Comp.SignedReal.val] using hcur)
        simp only [hdec, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
        exact ⟨0, Nat.zero_le _, by simp, hcur, (fun _ h => by cases h), by omega⟩
      · have hdec : (Comp.signedLe cur (D0, 0)).val = false := by
          cases h : (Comp.signedLe cur (D0, 0)).val with
          | false => rfl
          | true =>
            exfalso; have := (Comp.signedLe_val cur (D0, 0)).mp h
            simp only [Comp.SignedReal.val, sub_zero] at this; exact hcur this
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.signedAdd_cost]
        have hnxt_eq : (Comp.signedAdd cur (0, nu_C)).val = (cur.1 + 0, cur.2 + nu_C) := rfl
        have hnxt_val : Comp.SignedReal.val (cur.1 + 0, cur.2 + nu_C) = cur.val - nu_C := by
          simp [Comp.SignedReal.val]; ring
        have hle' : Comp.SignedReal.val (cur.1 + 0, cur.2 + nu_C) - (fuel : ℝ) * nu_C ≤ D0 := by
          rw [hnxt_val]; push_cast at hle; linarith
        obtain ⟨k, hk_le, hval, hleD0, hmin, hcost⟩ := ih (cur.1 + 0, cur.2 + nu_C) hle'
        rw [hnxt_eq]
        refine ⟨k + 1, by omega, ?_, hleD0, ?_, by omega⟩
        · rw [hval, hnxt_val]; push_cast; ring
        · intro k' hk'
          cases k' with
          | zero => simp; linarith
          | succ k'' =>
            have h := hmin k'' (by omega)
            rw [hnxt_val] at h
            push_cast; linarith
  cases parentB with
  | none =>
    simp only [computeSlotOrigin, Comp.pure_val, Comp.pure_cost]
    refine ⟨le_refl D0, by linarith, (fun _ h => by cases h), ?_⟩
    have hdiv : 0 ≤ S_C / nu_C := div_nonneg hS (le_of_lt hnu)
    norm_num; linarith
  | some b =>
    have hD0b : D0 < b := hD0_lt b rfl
    unfold computeSlotOrigin
    simp only [Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost]
    have hlt_iff : (Comp.realLt (D0 + S_C) b).val = true ↔ D0 + S_C < b := by simp [Comp.realLt]
    have hlt_cost : (Comp.realLt (D0 + S_C) b).cost = 1 := rfl
    by_cases hlt : D0 + S_C < b
    · have hdec : (Comp.realLt (D0 + S_C) b).val = true := hlt_iff.mpr hlt
      simp only [hdec, ↓reduceIte, Comp.pure_val, Comp.pure_cost, hlt_cost]
      have hdiv : 0 ≤ S_C / nu_C := div_nonneg hS (le_of_lt hnu)
      exact ⟨le_refl D0, by linarith, fun b' hb' => by cases Option.some.inj hb'; exact Or.inl ⟨hlt, trivial⟩,
        by norm_num; linarith⟩
    · have hge : b ≤ D0 + S_C := le_of_not_gt hlt
      have hdec : (Comp.realLt (D0 + S_C) b).val = false := by
        cases h : (Comp.realLt (D0 + S_C) b).val with
        | false => rfl
        | true => exact absurd (hlt_iff.mp h) hlt
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hlt_cost]
      set fuel := Nat.floor (S_C / nu_C) + 2
      have hdiv_nn : 0 ≤ S_C / nu_C := div_nonneg hS (le_of_lt hnu)
      have hfloor_lt : S_C / nu_C < (Nat.floor (S_C / nu_C) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfuel_ge : S_C ≤ (fuel : ℝ) * nu_C := by
        have h1 : S_C / nu_C ≤ (fuel : ℝ) := by dsimp only [fuel]; push_cast; linarith
        exact (div_le_iff₀ hnu).mp h1
      have hcur_val : Comp.SignedReal.val (b, 0) = b := by simp [Comp.SignedReal.val]
      have hstep_ok : Comp.SignedReal.val (b, 0) - (fuel : ℝ) * nu_C ≤ D0 := by rw [hcur_val]; linarith
      obtain ⟨k, hk_le, hval, hleD0, hmin, hcost⟩ := hstep fuel (b, 0) hstep_ok
      rw [hcur_val] at hval hmin
      have hk_pos : 1 ≤ k := by
        cases k with
        | zero => simp at hval; rw [hval] at hleD0; linarith
        | succ _ => omega
      have hlt_next : D0 < b - (k : ℝ) * nu_C + nu_C := by
        have hprev := hmin (k - 1) (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        rw [hcast] at hprev; linarith
      have hk_bound : (k : ℝ) ≤ 1 + S_C / nu_C := by
        have hprev := hmin (k - 1) (by omega)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk_pos, Nat.cast_one]
        rw [hcast] at hprev
        have h1 : ((k : ℝ) - 1) * nu_C < b - D0 := by linarith
        have h2 : ((k : ℝ) - 1) * nu_C ≤ S_C := by linarith
        have h3 : (k : ℝ) - 1 ≤ S_C / nu_C := (le_div_iff₀ hnu).mpr h2
        linarith
      refine ⟨hleD0, by rw [hval]; exact hlt_next,
        fun b' hb' => by cases Option.some.inj hb'; exact Or.inr ⟨hge, k, hk_pos, hval⟩, ?_⟩
      have hcostR : ((1 + (1 + (stepOriginBack D0 nu_C fuel (b, 0)).cost) : ℕ) : ℝ) ≤ 7 + 6 * (k : ℝ) := by
        have : 1 + (1 + (stepOriginBack D0 nu_C fuel (b, 0)).cost) ≤ 7 + 6 * k := by omega
        exact_mod_cast this
      linarith

/-- **Alignment Guarantee** (Section 4.3 + Lemma 4.3):
No parent nominal boundary `b_P + m * nu P` (`m : ℕ`) strictly splits an active nominal slot
`[orig + t * nu C, orig + (t + 1) * nu C)` of child `C` while `b_P + m * nu P ≤ D0 + S C`. -/
theorem parent_boundary_never_clips_active {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {C P : Fin ONH.K}
    (hCI : ONH.isInternal C = true) (hpc : ONH.forest.parent C = some P)
    {D0 bP : ℝ} (hD0_lt : D0 < bP)
    {t m : ℕ} :
    let orig := (computeSlotOrigin D0 (ONH.S C) (ONH.nu C) (some bP)).val
    let aC := orig + (t : ℝ) * ONH.nu C
    let bC := aC + ONH.nu C
    let bm := bP + (m : ℝ) * ONH.nu P
    ¬ (aC < bm ∧ bm < bC ∧ bm ≤ D0 + ONH.S C) := by
  intro orig aC bC bm ⟨h1, h2, h3⟩
  have hPI : ONH.isInternal P = true := ONH.isInternal_of_parent hpc
  have hnuC : 0 < ONH.nu C := ONH.nu_pos C hCI
  have hnuP : 0 < ONH.nu P := ONH.nu_pos P hPI
  have horig := computeSlotOrigin_spec D0 (ONH.S C) (ONH.nu C) (some bP) hnuC (ONH.S_nonneg C)
    (fun b hb => by cases Option.some.inj hb; exact hD0_lt)
  rcases horig.2.2.1 bP rfl with ⟨hlt_exp, _⟩ | ⟨_, j, _, horig_eq⟩
  · -- `D0 + S C < bP ≤ bm`, contradicting `bm ≤ D0 + S C`!
    have hbm_ge : bP ≤ bm := by
      dsimp only [bm]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    linarith
  · -- `orig = bP - j * nu C`
    have hno_int_between : ∀ (n : ℕ), bm = orig + (n : ℝ) * ONH.nu C → False := by
      intro n hbm_eq
      dsimp only [aC, bC] at h1 h2
      rw [hbm_eq] at h1 h2
      have ht_lt : (t : ℝ) < (n : ℝ) := by nlinarith
      have hn_lt : (n : ℝ) < (t : ℝ) + 1 := by nlinarith
      have ht_nat : t < n := by exact_mod_cast ht_lt
      have hn_nat : n < t + 1 := by exact_mod_cast hn_lt
      omega
    cases m with
    | zero =>
      apply hno_int_between j
      dsimp only [bm, orig]; rw [horig_eq]; simp
    | succ m' =>
      rcases ONH.dyadic_or_small_mass C P hCI hpc with ⟨k, hpow⟩ | hsmall
      · apply hno_int_between (j + (m' + 1) * 2 ^ k)
        dsimp only [bm, orig]; rw [horig_eq, hpow]; push_cast; ring
      · -- `2 * S C < nu P`, so `D0 + S C < bP + nu P ≤ bm`, contradicting `bm ≤ D0 + S C`!
        have hm1 : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
        dsimp only [bm] at h3
        nlinarith [ONH.S_nonneg C]

/-! ## Section 3: Evaluator Data Structures & Algorithm 2 (`scanZipper`, `visitSlots`, `visitNode`) -/

/-- A piece in an open internal node's topological list: either a registered child `c`
or a maximal nonempty contiguous unregistered run `[loIdx, hiIdx]` (inclusive) of child indices. -/
inductive EvalPiece (K : ℕ) where
  | reg (c : Fin K)
  | unreg (loIdx hiIdx : ℕ)
  deriving DecidableEq

/-- Per-node lifecycle status. -/
inductive EvalNodeStatus (K : ℕ) where
  | unopened
  | live (slotLo : ℝ) (expiry : ℝ) (pieces : List (EvalPiece K))
  | retired

/-- Mutable evaluator state over an `OrderedNormalizedHierarchy D` (`1 ≤ D.N`). -/
structure EvalState {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N) where
  sfm : splitFindminSFM.State D.N hN
  tent : Fin D.N → WithTop ℝ
  emitted : Fin D.N → WithTop ℝ
  status : Fin ONH.K → EvalNodeStatus ONH.K

/-- Decrease a leaf `y`'s tentative value to `min (st.tent y) val` (updating `st.sfm`)
if `y` has not yet emitted (`O(1)` ops). -/
noncomputable def decreaseLeaf {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (y : Fin D.N) (val : WithTop ℝ) (st : EvalState ONH hN) : Comp (EvalState ONH hN) :=
  Comp.bind (Comp.emit .arrayRead (st.emitted y)) fun em =>
    match em with
    | some _ => Comp.pure st
    | none =>
      Comp.bind (Comp.emit .arrayRead (st.tent y)) fun cur =>
      Comp.bind (KeyEntry.compWithTopMin cur val) fun m =>
      Comp.bind (Comp.emit .arrayRead (ONH.leafPos y)) fun p =>
      Comp.bind (splitFindminSFM.decrease st.sfm p val) fun sfm' =>
        Comp.emit .arrayWrite
          { st with sfm := sfm', tent := Function.update st.tent y m }

/-- Relax all outgoing arcs of a newly emitted leaf `x` at timestamp `d` (`O(|outAdj x|)` ops). -/
noncomputable def relaxOutAdj {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (d : ℝ) : List (Fin D.M) → EvalState ONH hN → Comp (EvalState ONH hN)
  | [], st => Comp.pure st
  | e :: rest, st =>
    Comp.bind (Comp.realAdd d (D.len e)) fun cand =>
    Comp.bind (decreaseLeaf (D.dst e) (cand : WithTop ℝ) st) fun st' =>
      relaxOutAdj d rest st'

/-- Split an unregistered run `.unreg lo hi` of node `X` (in nominal slot `[a, b)`) at the child `c_i`
containing minimizing state `xMin` (with finite key `z`), isolate `c_i` in `st.sfm`, post supplemental
boundary offers `max b (z + S(c_i) + gap)` at nonempty adjacent subruns, and return the replacement pieces. -/
noncomputable def splitRunAt {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (X : Fin ONH.K) (b z : ℝ)
    (lo hi : ℕ) (xMin : Fin D.N) (st : EvalState ONH hN) :
    Comp (List (EvalPiece ONH.K) × EvalState ONH hN) :=
  -- Locate immediate child `c_i` of `X` containing `xMin` via `queryLA` (`O(1)` ops).
  let lx := ONH.leaf xMin
  let dTarget := ONH.forest.depth X + 1
  if hdep : dTarget ≤ ONH.forest.depth lx then
    Comp.bind (aux.hIdx.queryLA lx dTarget hdep) fun ci =>
    Comp.bind (Comp.emit .arrayRead (aux.childIdx ci)) fun t =>
    Comp.bind (Comp.emit .arrayRead (ONH.leafLo ci)) fun loI =>
    Comp.bind (Comp.emit .arrayRead (ONH.leafHi ci)) fun hiI =>
    -- Up to 2 SFM splits to isolate `[loI, hiI)`!
    Comp.bind
      (if hlt1 : lo < t ∧ loI < D.N then
         splitFindminSFM.split st.sfm ⟨loI, hlt1.2⟩
       else Comp.pure st.sfm) fun sfm1 =>
    Comp.bind
      (if hlt2 : t < hi ∧ hiI < D.N then
         splitFindminSFM.split sfm1 ⟨hiI, hlt2.2⟩
       else Comp.pure sfm1) fun sfm2 =>
    let st1 : EvalState ONH hN := { st with sfm := sfm2 }
    -- Left supplemental boundary offer at `rep c_{t-1}` if `lo < t`:
    Comp.bind
      (if lo < t then
         Comp.bind (Comp.emit .arrayRead (aux.childArr X (t - 1))) fun ocL =>
           match ocL with
           | none => Comp.pure st1
           | some cL =>
             Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
             Comp.bind (Comp.realAdd s1 (ONH.gap X (t - 1))) fun s2 =>
             Comp.bind (Comp.realMax b s2) fun uL =>
               decreaseLeaf (ONH.rep cL) (uL : WithTop ℝ) st1
       else Comp.pure st1) fun st2 =>
    -- Right supplemental boundary offer at `rep c_{t+1}` if `t < hi`:
    Comp.bind
      (if t < hi then
         Comp.bind (Comp.emit .arrayRead (aux.childArr X (t + 1))) fun ocR =>
           match ocR with
           | none => Comp.pure st2
           | some cR =>
             Comp.bind (Comp.realAdd z (ONH.S ci)) fun s1 =>
             Comp.bind (Comp.realAdd s1 (ONH.gap X t)) fun s2 =>
             Comp.bind (Comp.realMax b s2) fun uR =>
               decreaseLeaf (ONH.rep cR) (uR : WithTop ℝ) st2
       else Comp.pure st2) fun st3 =>
    let piecesNew : List (EvalPiece ONH.K) :=
      (if lo < t then [.unreg lo (t - 1)] else []) ++
      [.reg ci] ++
      (if t < hi then [.unreg (t + 1) hi] else [])
    Comp.pure (piecesNew, st3)
  else Comp.pure ([.unreg lo hi], st)

/-- Query the current minimum key/position of an unregistered run `.unreg lo hi` of `X`
via `splitFindminSFM.findMin` on the left endpoint `leafLo c_{lo}`. -/
noncomputable def queryRunMin {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (X : Fin ONH.K) (lo : ℕ) (st : EvalState ONH hN) :
    Comp (Option (KeyEntry D.N)) :=
  Comp.bind (Comp.emit .arrayRead (aux.childArr X lo)) fun oc =>
    match oc with
    | none => Comp.pure none
    | some c0 =>
      let p0 := ONH.leafLo c0
      if hp : p0 < D.N then
        Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
          Comp.pure (some ke)
      else Comp.pure none

/-- Check whether `ke.key` is a finite due timestamp `z` in `[u', v')` with `z ≤ cap'` (`O(1)` ops). -/
noncomputable def checkDue (u' v' : ℝ) (cap' : WithTop ℝ) (key : WithTop ℝ) :
    Comp (Option ℝ) :=
  match key with
  | none => Comp.emit .branch none
  | some z =>
    Comp.bind (Comp.realLe u' z) fun geU =>
    Comp.bind (Comp.realLt z v') fun ltV =>
    Comp.bind (KeyEntry.compWithTopLe (z : WithTop ℝ) cap') fun leCap =>
      if geU && ltV && leCap then Comp.pure (some z) else Comp.pure none

theorem checkDue_spec (u' v' : ℝ) (cap' : WithTop ℝ) (key : WithTop ℝ) :
    (∀ z, (checkDue u' v' cap' key).val = some z ↔
      key = (z : WithTop ℝ) ∧ u' ≤ z ∧ z < v' ∧ (z : WithTop ℝ) ≤ cap') ∧
    (checkDue u' v' cap' key).cost ≤ 4 := by
  cases key with
  | top =>
    refine ⟨fun z => by simp [checkDue], by simp [checkDue]⟩
  | coe z0 =>
    unfold checkDue
    simp only [Comp.bind_val', Comp.bind_cost', KeyEntry.compWithTopLe_cost]
    have hle_iff : (Comp.realLe u' z0).val = true ↔ u' ≤ z0 := by simp [Comp.realLe]
    have hlt_iff : (Comp.realLt z0 v').val = true ↔ z0 < v' := by simp [Comp.realLt]
    have hcap_iff : (KeyEntry.compWithTopLe (z0 : WithTop ℝ) cap').val = true ↔ (z0 : WithTop ℝ) ≤ cap' :=
      KeyEntry.compWithTopLe_val (z0 : WithTop ℝ) cap'
    have hc1 : (Comp.realLe u' z0).cost = 1 := rfl
    have hc2 : (Comp.realLt z0 v').cost = 1 := rfl
    have hc3 : (if ((Comp.realLe u' z0).val && (Comp.realLt z0 v').val &&
        (KeyEntry.compWithTopLe (z0 : WithTop ℝ) cap').val) = true then
        Comp.pure (some z0) else Comp.pure none).cost = 0 := by
      split_ifs <;> rfl
    refine ⟨fun z => ?_, by omega⟩
    by_cases hcond : u' ≤ z0 ∧ z0 < v' ∧ (z0 : WithTop ℝ) ≤ cap'
    · have ht : ((Comp.realLe u' z0).val && (Comp.realLt z0 v').val &&
          (KeyEntry.compWithTopLe (z0 : WithTop ℝ) cap').val) = true := by
        rw [hle_iff.mpr hcond.1, hlt_iff.mpr hcond.2.1, hcap_iff.mpr hcond.2.2]; rfl
      simp only [ht, ↓reduceIte, Comp.pure_val, Option.some.injEq, WithTop.coe_inj]
      exact ⟨fun h => ⟨h, h ▸ hcond.1, h ▸ hcond.2.1, h ▸ hcond.2.2⟩, fun h => h.1⟩
    · have hf : ((Comp.realLe u' z0).val && (Comp.realLt z0 v').val &&
          (KeyEntry.compWithTopLe (z0 : WithTop ℝ) cap').val) = false := by
        cases h1 : (Comp.realLe u' z0).val <;> cases h2 : (Comp.realLt z0 v').val <;>
          cases h3 : (KeyEntry.compWithTopLe (z0 : WithTop ℝ) cap').val
        all_goals try rfl
        exact absurd ⟨hle_iff.mp h1, hlt_iff.mp h2, hcap_iff.mp h3⟩ hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Comp.pure_val, reduceCtorEq, false_iff, WithTop.coe_inj]
      rintro ⟨rfl, h1, h2, h3⟩; exact hcond ⟨h1, h2, h3⟩

/-- **Algorithm 2 (`Scan`) Zipper Loop**:
Scans the live piece list of internal node `X` during portion `[u', v')` of nominal slot `[a, b)`
under inclusive cap `cap'`, recursively calling `visitChild` on registered children and splitting
any unregistered run with a due minimum (resuming immediately at the first newly created piece).
Retires completed/retired `.reg c` pieces from the surviving list. -/
noncomputable def scanZipper {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (b u' v' : ℝ) (cap' : WithTop ℝ) :
    ℕ → List (EvalPiece ONH.K) → List (EvalPiece ONH.K) → EvalState ONH hN →
    Comp (List (EvalPiece ONH.K) × EvalState ONH hN)
  | 0, doneRev, todo, st => Comp.pure (doneRev.reverse ++ todo, st)
  | _ + 1, doneRev, [], st => Comp.pure (doneRev.reverse, st)
  | fuel + 1, doneRev, .unreg lo hi :: rest, st =>
    Comp.bind (queryRunMin aux X lo st) fun oke =>
      match oke with
      | none => scanZipper aux visitChild X b u' v' cap' fuel (.unreg lo hi :: doneRev) rest st
      | some ke =>
        Comp.bind (checkDue u' v' cap' ke.key) fun oz =>
          match oz with
          | none => scanZipper aux visitChild X b u' v' cap' fuel (.unreg lo hi :: doneRev) rest st
          | some z =>
            Comp.bind (Comp.emit .arrayRead (ONH.posLeaf ke.idx)) fun xMin =>
            Comp.bind (splitRunAt aux X b z lo hi xMin st) fun ⟨newPieces, st'⟩ =>
              scanZipper aux visitChild X b u' v' cap' fuel doneRev (newPieces ++ rest) st'
  | fuel + 1, doneRev, .reg c :: rest, st =>
    Comp.bind (visitChild c u' v' cap' (some b) st) fun st' =>
    Comp.bind (Comp.emit .arrayRead (st'.status c)) fun sc =>
      match sc with
      | .retired => scanZipper aux visitChild X b u' v' cap' fuel doneRev rest st'
      | _ => scanZipper aux visitChild X b u' v' cap' fuel (.reg c :: doneRev) rest st'

/-- Slot-stepping loop for a live internal node `X` across its nominal slots `[slotLo, slotLo + nu X)`
intersecting `[u, v)` under effective cap `cap' = min cap expiry`.
Advances `slotLo` ONLY when a nominal slot completes (`slotLo + nu X ≤ v`); when clipped (`v < slotLo + nu X`),
preserves `slotLo` for resumption in the next external cell (Lemma 7.7).
Retires `X` as soon as `pieces' = []` or `cap' < min v (slotLo + nu X)`. -/
noncomputable def visitSlots {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (u v : ℝ) (cap' : WithTop ℝ) :
    ℕ → ℝ → ℝ → List (EvalPiece ONH.K) → EvalState ONH hN → Comp (EvalState ONH hN)
  | 0, slotLo, expiry, pieces, st =>
    Comp.emit .arrayWrite
      { st with status := Function.update st.status X (.live slotLo expiry pieces) }
  | fuel + 1, slotLo, expiry, pieces, st =>
    match pieces with
    | [] =>
      Comp.emit .arrayWrite { st with status := Function.update st.status X .retired }
    | _ :: _ =>
      Comp.bind (Comp.realLt slotLo v) fun ltV =>
      Comp.bind (KeyEntry.compWithTopLe (slotLo : WithTop ℝ) cap') fun leCap =>
        if ltV && leCap then
          Comp.bind (Comp.realAdd slotLo (ONH.nu X)) fun b =>
          Comp.bind (Comp.realMax u slotLo) fun u' =>
          Comp.bind (Comp.realMin v b) fun v' =>
          let zFuel := 4 * aux.childLen X + 2
          Comp.bind (scanZipper aux visitChild X b u' v' cap' zFuel [] pieces st) fun ⟨pieces', st1⟩ =>
          -- Check retirement: `pieces' = []` or `cap' < v'` (i.e. `¬ (v' ≤ cap')`)!
          Comp.bind (KeyEntry.compWithTopLe (v' : WithTop ℝ) cap') fun vLeCap =>
          match pieces' with
          | [] =>
            Comp.emit .arrayWrite { st1 with status := Function.update st1.status X .retired }
          | _ :: _ =>
            if !vLeCap then
              Comp.emit .arrayWrite { st1 with status := Function.update st1.status X .retired }
            else
              -- Not retired: advance `slotLo` iff `b ≤ v`, else clipped (retain `slotLo`) and stop!
              Comp.bind (Comp.realLe b v) fun bLeV =>
                if bLeV then
                  visitSlots aux visitChild X u v cap' fuel b expiry pieces' st1
                else
                  Comp.emit .arrayWrite
                    { st1 with status := Function.update st1.status X (.live slotLo expiry pieces') }
        else
          Comp.emit .arrayWrite
            { st with status := Function.update st.status X (.live slotLo expiry pieces) }

/-- Number of nominal slots of unit `nu` needed to cross `[lo, hi]`. -/
noncomputable def slotsFuel (lo hi nu : ℝ) : ℕ :=
  if hi < lo then 0 else Nat.floor ((hi - lo) / nu) + 2

/-- Visit a hierarchy node `X` (either leaf or internal) on portion `[u, v)` with inclusive cap `cap`
and optional parent nominal right endpoint `parentB` (`none` at roots).
Structurally recursive on `hRem = ONH.K - ONH.forest.depth X`. -/
noncomputable def visitNode {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) :
    ℕ → Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ → EvalState ONH hN → Comp (EvalState ONH hN)
  | 0, _, _, _, _, _, st => Comp.pure st
  | hRem + 1, X, u, v, cap, parentB, st =>
    Comp.bind (Comp.emit .arrayRead (st.status X)) fun stX =>
      match stX with
      | .retired => Comp.pure st
      | .unopened =>
        if ONH.isInternal X then
          -- Query current minimum of `X`'s interval `[leafLo X, leafHi X)`.
          let p0 := ONH.leafLo X
          if hp : p0 < D.N then
            Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
            Comp.bind (checkDue u v cap ke.key) fun oz =>
              match oz with
              | none => Comp.pure st
              | some D0 =>
                Comp.bind (computeSlotOrigin D0 (ONH.S X) (ONH.nu X) parentB) fun orig =>
                Comp.bind (Comp.realAdd D0 (ONH.S X)) fun expiry =>
                Comp.bind (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' =>
                  let d := aux.childLen X
                  let initPieces : List (EvalPiece ONH.K) :=
                    if 0 < d then [.unreg 0 (d - 1)] else []
                  let sFuel := slotsFuel orig (min v expiry) (ONH.nu X)
                  Comp.bind
                    (Comp.emit .arrayWrite
                      { st with status := Function.update st.status X (.live orig expiry initPieces) }) fun stOpen =>
                    visitSlots aux (visitNode aux hRem) X u v cap' sFuel orig expiry initPieces stOpen
          else Comp.pure st
        else
          -- Leaf node `X = ONH.leaf x`: emit its due value once and relax all outgoing arcs!
          let x := ONH.rep X
          Comp.bind (Comp.emit .arrayRead (st.tent x)) fun cur =>
          Comp.bind (checkDue u v cap cur) fun oz =>
            match oz with
            | none => Comp.pure st
            | some d =>
              Comp.bind
                (Comp.emitN .arrayWrite 2
                  { st with
                    emitted := Function.update st.emitted x (d : WithTop ℝ)
                    status := Function.update st.status X .retired }) fun st1 =>
                relaxOutAdj d (D.outAdj x) st1
      | .live slotLo expiry pieces =>
        Comp.bind (KeyEntry.compWithTopMin cap (expiry : WithTop ℝ)) fun cap' =>
          let sFuel := slotsFuel slotLo (min v expiry) (ONH.nu X)
          visitSlots aux (visitNode aux hRem) X u v cap' sFuel slotLo expiry pieces st

/-! ## Section 4: Top-Level Drivers (`evaluateOrderedNormalized`, `evaluateHierarchy`, `evalClippedRoot`) -/

/-- Initialize the SFM structure on leaf-DFS keys and split at every root boundary `leafLo r > 0`
so every root `r` owns its exact SFM interval `[leafLo r, leafHi r)`! -/
noncomputable def initEvalState {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N)
    (initOffer : Fin D.N → WithTop ℝ) : Comp (EvalState ONH hN) :=
  -- Build leaf-order key array `keys p = initOffer (ONH.posLeaf p)` in `O(N)` ops.
  Comp.bind
    (Comp.foldlM
      (fun (arr : Fin D.N → WithTop ℝ) (p : Fin D.N) =>
        Comp.emitN .arrayWrite 2 (Function.update arr p (initOffer (ONH.posLeaf p))))
      (fun _ => ⊤) (List.finRange D.N)) fun keys =>
  Comp.bind (splitFindminSFM.init (k := D.N) (hk := hN) keys) fun sfm0 =>
  -- Split SFM at each `ONH.leafLo r` with `0 < ONH.leafLo r < D.N` across `ONH.rootOrder`!
  -- Wait: avoid splitting twice at the same cut (all roots have disjoint `[leafLo r, leafHi r)`,
  -- so `leafLo r` are all distinct!).
  Comp.bind
    (Comp.foldlM
      (fun (sfm : splitFindminSFM.State D.N hN) (r : Fin ONH.K) =>
        let lo := ONH.leafLo r
        if h : 0 < lo ∧ lo < D.N then
          splitFindminSFM.split sfm ⟨lo, h.2⟩
        else Comp.pure sfm)
      sfm0 ONH.rootOrder) fun sfm1 =>
  Comp.pure
    { sfm := sfm1
      tent := initOffer
      emitted := fun _ => ⊤
      status := fun _ => .unopened }

/-- Process all roots in condensation order `ONH.rootOrder` (ordinary evaluation, Section 4.3). -/
noncomputable def processRoots {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) : List (Fin ONH.K) → EvalState ONH hN → Comp (EvalState ONH hN)
  | [], st => Comp.pure st
  | r :: rest, st =>
    let p0 := ONH.leafLo r
    if hp : p0 < D.N then
      Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
        match ke.key with
        | none => processRoots aux rest st
        | some D0 =>
          Comp.bind (Comp.realAdd D0 (ONH.S r)) fun exp =>
          Comp.bind (Comp.realAdd exp 1) fun hi =>
          Comp.bind (visitNode aux (ONH.K - ONH.forest.depth r) r D0 hi (exp : WithTop ℝ) none st) fun st' =>
            processRoots aux rest st'
    else processRoots aux rest st

/-- **Algorithm 2 on an `OrderedNormalizedHierarchy D`** (Section 4.3):
Evaluates all roots in condensation order from initial offer map `initOffer`. -/
noncomputable def evaluateOrderedNormalized {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (initOffer : Fin D.N → WithTop ℝ) : Comp (EvalOutput D) :=
  if hN0 : D.N = 0 then
    Comp.pure { emitted := fun _ => ⊤, tent := initOffer }
  else
    have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    Comp.bind (buildEvalAux ONH) fun aux =>
    Comp.bind (initEvalState ONH hN initOffer) fun st0 =>
    Comp.bind (processRoots aux ONH.rootOrder st0) fun stF =>
      Comp.pure { emitted := stF.emitted, tent := stF.tent }

/-- **Full End-to-End Hierarchy Evaluation (Section 4, Lemmas 4.3–4.7)**:
Reduces the `Q` initial offers, normalizes the hierarchy (`normalizeHierarchy`),
orders children & gap certificates (`orderChildren`), and runs Algorithm 2
(`evaluateOrderedNormalized`). -/
noncomputable def evaluateHierarchy {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ)) : Comp (EvalOutput D) :=
  Comp.bind (reduceInitOffers D initList) fun initOffer =>
  Comp.bind (normalizeHierarchy H.toOrderedHierarchy hex) fun NH =>
  Comp.bind (orderChildren NH) fun ONH =>
    evaluateOrderedNormalized ONH initOffer

/-- Post a list of external offers `(x, v)` before visiting a clipped cell (`O(|offers|)` ops). -/
noncomputable def postExtOffers {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N} :
    List (Fin D.N × ℝ) → EvalState ONH hN → Comp (EvalState ONH hN)
  | [], st => Comp.pure st
  | (x, v) :: rest, st =>
    Comp.bind (decreaseLeaf x (v : WithTop ℝ) st) fun st' =>
      postExtOffers rest st'

/-- Visit a single-root hierarchy across consecutive external cells `[j * q, (j + 1) * q)`
for `j = 0, 1, ..., J - 1` (Lemma 7.7 / `lem:clip`). -/
noncomputable def clippedCellLoop {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (r : Fin ONH.K) (q : ℝ) (J : ℕ)
    (extOffers : Fin J → List (Fin D.N × ℝ)) :
    (j : ℕ) → ℝ → EvalState ONH hN → Comp (EvalState ONH hN)
  | j, curLo, st =>
    if hj : j < J then
      Comp.bind (postExtOffers (extOffers ⟨j, hj⟩) st) fun st1 =>
      Comp.bind (Comp.realAdd curLo q) fun nextLo =>
      Comp.bind (visitNode aux (ONH.K - ONH.forest.depth r) r curLo nextLo ⊤ none st1) fun st2 =>
        clippedCellLoop aux r q J extOffers (j + 1) nextLo st2
    else Comp.pure st
termination_by j => J - j

/-- **Lemma 7.7 (`lem:clip`) Single-Root Clipped-Cell Evaluator**:
Visits a single-root `OrderedNormalizedHierarchy D` (with all units `≤ q`) across consecutive
external cells `[j * q, (j + 1) * q)` (`j < J`), posting feasible external offers `extOffers j`
right before cell `j`, clipping local slots at cell boundaries, and resuming clipped slots at
their first live rank in the next cell. -/
noncomputable def evalClippedRoot {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (r : Fin ONH.K) (q : ℝ) (J : ℕ)
    (initOffer : Fin D.N → WithTop ℝ)
    (extOffers : Fin J → List (Fin D.N × ℝ)) : Comp (EvalOutput D) :=
  if hN0 : D.N = 0 then
    Comp.pure { emitted := fun _ => ⊤, tent := initOffer }
  else
    have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    Comp.bind (buildEvalAux ONH) fun aux =>
    Comp.bind (initEvalState ONH hN initOffer) fun st0 =>
    Comp.bind (clippedCellLoop aux r q J extOffers 0 0 st0) fun stF =>
      Comp.pure { emitted := stF.emitted, tent := stF.tent }


end SSSP.Evaluation
