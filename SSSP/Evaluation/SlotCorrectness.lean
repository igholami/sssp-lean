import SSSP.Evaluation.SlotInvariants

/-! Semantic soundness of tentative and emitted labels, independently of the
split-findmin representation invariant. -/
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Every stored label is an upper bound on physical source distance. -/
def LabelsFeasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (sources : List (Fin phys.n × ℝ)) (st : EvalState ONH hN) : Prop :=
  (∀ x, targetDist phys sources (D.proj x) ≤ st.tent x) ∧
  (∀ x, targetDist phys sources (D.proj x) ≤ st.emitted x)

theorem decreaseLeaf_labelsFeasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : LabelsFeasible sources st) (y : Fin D.N) (val : WithTop ℝ)
    (hv : targetDist phys sources (D.proj y) ≤ val) :
    LabelsFeasible sources (decreaseLeaf y val st).val := by
  unfold decreaseLeaf
  simp only [Comp.bind_val', Comp.emit_val]
  cases he : st.emitted y with
  | coe d => exact hf
  | top =>
    simp only [Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
    constructor
    · intro x
      change targetDist phys sources (D.proj x) ≤ Function.update st.tent y (min (st.tent y) val) x
      by_cases hx : x = y
      · subst x
        simp only [Function.update_self]
        exact le_min (hf.1 y) hv
      · rw [Function.update_of_ne hx]
        exact hf.1 x
    · exact hf.2

theorem relaxOutAdj_labelsFeasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} (x : Fin D.N) (d : ℝ)
    (hd : targetDist phys sources (D.proj x) ≤ (d : WithTop ℝ)) :
    ∀ (es : List (Fin D.M)) (st : EvalState ONH hN),
      LabelsFeasible sources st → (∀ e ∈ es, D.src e = x) →
      LabelsFeasible sources (relaxOutAdj d es st).val := by
  intro es
  induction es with
  | nil => intro st hf _; exact hf
  | cons e es ih =>
    intro st hf hsrc
    have hv : targetDist phys sources (D.proj (D.dst e)) ≤
        ((d + D.len e : ℝ) : WithTop ℝ) := by
      have harc := D.arc_feasible e
      rw [hsrc e (List.mem_cons_self ..)] at harc
      exact (targetDist_le_add_dist phys sources (D.proj x) (D.proj (D.dst e))).trans
        (by simpa only [WithTop.coe_add] using add_le_add hd harc)
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact ih _ (decreaseLeaf_labelsFeasible hf (D.dst e) _ hv)
      (fun e he => hsrc e (List.mem_cons_of_mem _ he))
/-- Emitting a due leaf and relaxing its outgoing arcs preserves physical
upper bounds. This includes the actual leaf branch of the recursive evaluator. -/
theorem visitNode_leaf_labelsFeasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : LabelsFeasible sources st) (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (hs : st.status X = .unopened) (hl : ONH.isInternal X = false) :
    LabelsFeasible sources (visitNode aux (fuel + 1) X u v cap parentB st).val := by
  simp only [visitNode, Comp.bind_val', Comp.emit_val, hs, hl, Bool.false_eq_true,
    ↓reduceIte]
  cases hd : (checkDue u v cap (st.tent (ONH.rep X))).val with
  | none => exact hf
  | some d =>
    have hkey := ((checkDue_spec u v cap (st.tent (ONH.rep X))).1 d).mp hd
    have hdist : targetDist phys sources (D.proj (ONH.rep X)) ≤ (d : WithTop ℝ) :=
      hkey.1 ▸ hf.1 (ONH.rep X)
    simp only [Comp.bind_val', Comp.emitN_val]
    apply relaxOutAdj_labelsFeasible (ONH.rep X) d hdist
    · constructor
      · exact hf.1
      · intro y
        change targetDist phys sources (D.proj y) ≤
          Function.update st.emitted (ONH.rep X) (d : WithTop ℝ) y
        by_cases hy : y = ONH.rep X
        · subst y; simpa only [Function.update_self] using hdist
        · rw [Function.update_of_ne hy]; exact hf.2 y
    · intro e he
      exact (D.outAdj_mem (ONH.rep X) e).mp he

theorem decreaseLeaf_emitted_eq {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (y : Fin D.N) (val : WithTop ℝ) (st : EvalState ONH hN) :
    (decreaseLeaf y val st).val.emitted = st.emitted := by
  unfold decreaseLeaf
  simp only [Comp.bind_val', Comp.emit_val]
  cases st.emitted y <;> rfl

theorem relaxOutAdj_emitted_eq {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (d : ℝ) (es : List (Fin D.M)) (st : EvalState ONH hN) :
    (relaxOutAdj d es st).val.emitted = st.emitted := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [relaxOutAdj, Comp.bind_val', Comp.realAdd_val]
    exact (ih _).trans (decreaseLeaf_emitted_eq _ _ _)

/-- A leaf whose tight timestamp is due emits that timestamp exactly. -/
theorem visitNode_leaf_emitted {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (aux : EvalAux ONH)
    (fuel : ℕ) (X : Fin ONH.K) (u v d : ℝ) (cap : WithTop ℝ) (parentB : Option ℝ)
    (hs : st.status X = .unopened) (hl : ONH.isInternal X = false)
    (ht : st.tent (ONH.rep X) = (d : WithTop ℝ))
    (hu : u ≤ d) (hv : d < v) (hc : (d : WithTop ℝ) ≤ cap) :
    (visitNode aux (fuel + 1) X u v cap parentB st).val.emitted (ONH.rep X) =
      (d : WithTop ℝ) := by
  have hd := ((checkDue_spec u v cap (st.tent (ONH.rep X))).1 d).mpr ⟨ht, hu, hv, hc⟩
  simp only [visitNode, Comp.bind_val', Comp.emit_val, hs, hl, Bool.false_eq_true,
    ↓reduceIte, hd, Comp.emitN_val]
  rw [relaxOutAdj_emitted_eq]
  exact Function.update_self _ _ _

/-- Feasible input offers establish the full semantic invariant before any visit. -/
theorem initEvalState_feasible {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (hN : 1 ≤ D.N)
    (sources : List (Fin phys.n × ℝ)) (offer : Fin D.N → WithTop ℝ)
    (hoff : ∀ x, targetDist phys sources (D.proj x) ≤ offer x) :
    FeasInv ONH sources (initEvalState ONH hN offer).val := by
  obtain ⟨cuts, hs, ht, he, hstatus, hc⟩ := initEvalState_spec ONH hN offer
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [ht]; exact hoff x
  · intro x; rw [he]; exact le_top
  · intro X lo expiry pieces h
    rw [hstatus] at h
    cases h

/-- Reducing feasible offers preserves their physical upper-bound meaning. -/
theorem reduceInitOffers_feasible {phys : Multigraph} (D : StateGraph phys)
    (sources : List (Fin phys.n × ℝ)) (offers : List (Fin D.N × ℝ))
    (hoff : ∀ x v, (x, v) ∈ offers →
      targetDist phys sources (D.proj x) ≤ (v : WithTop ℝ)) :
    ∀ x, targetDist phys sources (D.proj x) ≤ (reduceInitOffers D offers).val x := by
  intro x
  exact (reduceInitOffers_spec D offers).2.1 x _ (hoff x)

/-- A tight offer forces a still-unemitted leaf's feasible tentative label to
become exact. This is the local propagation step for a tight state walk. -/
theorem decreaseLeaf_tight {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : LabelsFeasible sources st) (y : Fin D.N) (d : ℝ)
    (hem : st.emitted y = ⊤)
    (hd : (d : WithTop ℝ) = targetDist phys sources (D.proj y)) :
    (decreaseLeaf y (d : WithTop ℝ) st).val.tent y =
      targetDist phys sources (D.proj y) := by
  unfold decreaseLeaf
  simp only [Comp.bind_val', Comp.emit_val, hem, KeyEntry.compWithTopMin_val]
  change Function.update st.tent y (min (st.tent y) (d : WithTop ℝ)) y = _
  rw [Function.update_self, hd, min_eq_right (hf.1 y)]

/-- A tight witness protects every state on each of its prefixes. -/
theorem tightWitness_prefix_protected {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {x y z : Fin D.N} {d : ℝ}
    (hi : H.initOffer x = (d : WithTop ℝ))
    (p : D.Walk x y) (q : D.Walk y z)
    (ht : ((d + (p.append q).len : ℝ) : WithTop ℝ) =
      targetDist phys H.sources (D.proj z)) : H.Protected y :=
  ⟨{ start := x, walk := p, startVal := d, init_eq := hi,
      tight := H.prefix_tight hi p q ht }⟩

/-- A protected state has finite physical target distance. -/
theorem protected_target_ne_top {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {y : Fin D.N} (hy : H.Protected y) :
    targetDist phys H.sources (D.proj y) ≠ ⊤ := by
  obtain ⟨w⟩ := hy
  rw [← w.tight]
  exact WithTop.coe_ne_top

/-- Opening an internal node at a feasible witnessed minimum gives a sound
permanent cap for every descendant. This is the semantic opening step. -/
theorem opening_expiry_feasible {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (sources : List (Fin phys.n × ℝ))
    (X : Fin ONH.K) (x : Fin D.N) (d : ℝ)
    (hx : ONH.forest.IsAncestor X (ONH.leaf x))
    (hd : targetDist phys sources (D.proj x) ≤ (d : WithTop ℝ)) :
    ∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys sources (D.proj y) ≤ ((d + ONH.S X : ℝ) : WithTop ℝ) := by
  intro y hy
  have hdiam := ONH.phys_diam_le X x y hx hy
  exact (targetDist_le_add_dist phys sources (D.proj x) (D.proj y)).trans
    (by simpa only [WithTop.coe_add] using add_le_add hd hdiam)

/-- Recording a live node with a justified expiry preserves the full semantic
invariant, including expiry soundness for all other live nodes. -/
theorem opening_status_feasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : FeasInv ONH sources st) (X : Fin ONH.K) (slotLo expiry : ℝ)
    (pieces : List (EvalPiece ONH.K))
    (hexp : ∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys sources (D.proj y) ≤ (expiry : WithTop ℝ)) :
    FeasInv ONH sources
      { st with status := Function.update st.status X (.live slotLo expiry pieces) } := by
  refine ⟨hf.tent_feas, hf.emit_feas, ?_⟩
  intro Y lo ex ps h y hy
  by_cases hYX : Y = X
  · subst Y
    simp only [Function.update_self] at h
    cases h
    exact hexp y hy
  · simp only [Function.update_of_ne hYX] at h
    exact hf.live_expiry_feas Y lo ex ps h y hy

/-- The zipper preserves any state invariant preserved by its two state-changing
steps. Querying minima and testing due timestamps do not mutate labels. -/
theorem scanZipper_state_invariant {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ →
      EvalState ONH hN → Comp (EvalState ONH hN))
    (X : Fin ONH.K) (b u v : ℝ) (cap : WithTop ℝ)
    (P : EvalState ONH hN → Prop)
    (hchild : ∀ c st, P st → P (visitChild c u v cap (some b) st).val)
    (hsplit : ∀ lo hi x z st, P st →
      P (splitRunAt aux X b z lo hi x st).val.2) :
    ∀ fuel doneRev todo st, P st →
      P (scanZipper aux visitChild X b u v cap fuel doneRev todo st).val.2 := by
  intro fuel
  induction fuel with
  | zero => intro doneRev todo st hp; exact hp
  | succ fuel ih =>
    intro doneRev todo st hp
    cases todo with
    | nil => exact hp
    | cons piece rest =>
      cases piece with
      | unreg lo hi =>
        simp only [scanZipper, Comp.bind_val']
        cases hquery : (queryRunMin aux X lo st).val with
        | none => exact ih _ _ st hp
        | some ke =>
          simp only [Comp.bind_val']
          cases hdue : (checkDue u v cap ke.key).val with
          | none => simpa only [hdue] using ih (EvalPiece.unreg lo hi :: doneRev) rest st hp
          | some z =>
            simp only [hdue, Comp.bind_val', Comp.emit_val]
            exact ih _ _ _ (hsplit lo hi (ONH.posLeaf ke.idx) z st hp)
      | reg c =>
        simp only [scanZipper, Comp.bind_val', Comp.emit_val]
        have hc := hchild c st hp
        cases (visitChild c u v cap (some b) st).val.status c <;>
          exact ih _ _ _ hc

/-- Slot stepping changes labels only through its zipper scans. All retirement,
resumption, and fuel-exhaustion writes preserve label feasibility. -/
theorem visitSlots_labelsFeasible_of_scans {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ →
      EvalState ONH hN → Comp (EvalState ONH hN))
    (sources : List (Fin phys.n × ℝ)) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ)
    (hscan : ∀ b a c pieces st, LabelsFeasible sources st →
      LabelsFeasible sources
        (scanZipper aux visitChild X b a c cap (4 * aux.childLen X + 2)
          [] pieces st).val.2) :
    ∀ fuel lo expiry pieces st, LabelsFeasible sources st →
      LabelsFeasible sources
        (visitSlots aux visitChild X u v cap fuel lo expiry pieces st).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo expiry pieces st hf
    exact hf
  | succ fuel ih =>
    intro lo expiry pieces st hf
    cases pieces with
    | nil => exact hf
    | cons p ps =>
      simp only [visitSlots, Comp.bind_val']
      by_cases hg : ((Comp.realLt lo v).val && (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap).val) = true
      · simp only [hg, ↓reduceIte, Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.realMin_val]
        generalize heq :
          (scanZipper aux visitChild X (lo + ONH.nu X) (max u lo)
            (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2)
            [] (p :: ps) st).val = res
        have hr := hscan (lo + ONH.nu X) (max u lo) (min v (lo + ONH.nu X)) (p :: ps) st hf
        rw [heq] at hr
        rcases res with ⟨pieces', st'⟩
        dsimp only at hr ⊢
        cases pieces' with
        | nil => exact hr
        | cons p' ps' =>
          split_ifs
          · exact hr
          · simp only [Comp.bind_val']
            split_ifs
            · exact ih _ _ _ _ hr
            · exact hr
      · simpa only [hg, Bool.false_eq_true, ↓reduceIte, Comp.emit_val, LabelsFeasible] using hf

/-- Retiring a node removes a cap obligation and cannot invalidate any label. -/
theorem retire_status_feasible {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {sources : List (Fin phys.n × ℝ)} {st : EvalState ONH hN}
    (hf : FeasInv ONH sources st) (X : Fin ONH.K) :
    FeasInv ONH sources { st with status := Function.update st.status X .retired } := by
  refine ⟨hf.tent_feas, hf.emit_feas, ?_⟩
  intro Y lo ex ps h y hy
  by_cases hYX : Y = X
  · subst Y; simp only [Function.update_self] at h; cases h
  · simp only [Function.update_of_ne hYX] at h
    exact hf.live_expiry_feas Y lo ex ps h y hy

/-- Semantic slot-loop induction: every scan preserves feasibility, and every
live-status write uses the same justified permanent expiry. -/
theorem visitSlots_feas_of_scans {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH)
    (visitChild : Fin ONH.K → ℝ → ℝ → WithTop ℝ → Option ℝ →
      EvalState ONH hN → Comp (EvalState ONH hN))
    (sources : List (Fin phys.n × ℝ)) (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ)
    (expiry : ℝ)
    (hexp : ∀ y, ONH.forest.IsAncestor X (ONH.leaf y) →
      targetDist phys sources (D.proj y) ≤ (expiry : WithTop ℝ))
    (hscan : ∀ b a c pieces st, FeasInv ONH sources st →
      FeasInv ONH sources
        (scanZipper aux visitChild X b a c cap (4 * aux.childLen X + 2)
          [] pieces st).val.2) :
    ∀ fuel lo pieces st, FeasInv ONH sources st →
      FeasInv ONH sources
        (visitSlots aux visitChild X u v cap fuel lo expiry pieces st).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo pieces st hf
    exact opening_status_feasible hf X lo expiry pieces hexp
  | succ fuel ih =>
    intro lo pieces st hf
    cases pieces with
    | nil => exact retire_status_feasible hf X
    | cons p ps =>
      simp only [visitSlots, Comp.bind_val']
      by_cases hg : ((Comp.realLt lo v).val && (KeyEntry.compWithTopLe (lo : WithTop ℝ) cap).val) = true
      · simp only [hg, ↓reduceIte, Comp.bind_val', Comp.realAdd_val, Comp.realMax_val, Comp.realMin_val]
        generalize heq :
          (scanZipper aux visitChild X (lo + ONH.nu X) (max u lo)
            (min v (lo + ONH.nu X)) cap (4 * aux.childLen X + 2)
            [] (p :: ps) st).val = res
        have hr := hscan (lo + ONH.nu X) (max u lo) (min v (lo + ONH.nu X)) (p :: ps) st hf
        rw [heq] at hr
        rcases res with ⟨pieces', st'⟩
        dsimp only at hr ⊢
        cases pieces' with
        | nil => exact retire_status_feasible hr X
        | cons p' ps' =>
          split_ifs
          · exact retire_status_feasible hr X
          · simp only [Comp.bind_val']
            split_ifs
            · exact ih _ _ _ hr
            · exact opening_status_feasible hr X lo expiry (p' :: ps') hexp
      · simpa only [hg, Bool.false_eq_true, ↓reduceIte, Comp.emit_val] using
          opening_status_feasible hf X lo expiry (p :: ps) hexp

end SSSP.Evaluation
