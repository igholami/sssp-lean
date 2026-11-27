import SSSP.Outer.TreeEdgeWeights
import SSSP.Primitives.DirectedAdjacency

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local

noncomputable def rootValueStep {n : ℕ} (parent : Fin n → Option (Fin n))
    (weight : Fin n → ℝ) (v : Fin n)
    (labels : (Fin n → ℝ) × (Fin n → ℝ)) : Comp ((Fin n → ℝ) × (Fin n → ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (parent v)) fun op =>
    match op with
    | none => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun z =>
        Comp.emitN .arrayWrite 2 (Function.update labels.1 v z, Function.update labels.2 v z)
    | some p =>
        Comp.bind (Comp.emit .arrayRead (weight v)) fun w =>
        Comp.bind (Comp.emit .arrayRead (labels.1 p)) fun R =>
        Comp.bind (Comp.emit .arrayRead (labels.2 p)) fun r =>
        Comp.bind (Comp.realAdd R w) fun R' =>
        Comp.bind (Comp.realMax r w) fun r' =>
          Comp.emitN .arrayWrite 2 (Function.update labels.1 v R', Function.update labels.2 v r')

theorem rootValueStep_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (weight : Fin n → ℝ) (v : Fin n) (labels) :
    (rootValueStep parent weight v labels).cost ≤ 10 := by
  unfold rootValueStep
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  cases parent v <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.realAdd_cost,
    Comp.realMax_cost, Comp.emitN_cost]

noncomputable def rootValueLoop {n : ℕ} (parent : Fin n → Option (Fin n))
    (weight : Fin n → ℝ) : List (Fin n) → ((Fin n → ℝ) × (Fin n → ℝ)) →
      Comp ((Fin n → ℝ) × (Fin n → ℝ))
  | [], labels => Comp.pure labels
  | v :: rest, labels => Comp.bind (rootValueStep parent weight v labels) (rootValueLoop parent weight rest)

theorem rootValueLoop_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (weight : Fin n → ℝ) (order : List (Fin n)) (labels) :
    (rootValueLoop parent weight order labels).cost ≤ 10 * order.length := by
  induction order generalizing labels with
  | nil => simp [rootValueLoop, Comp.pure_cost]
  | cons v rest ih =>
    have hs := rootValueStep_cost parent weight v labels
    have hr := ih (rootValueStep parent weight v labels).val
    simp only [rootValueLoop, Comp.bind_cost', List.length_cons]
    omega

theorem rootValueLoop_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (weight : Fin n → ℝ) (R r : Fin n → ℝ)
    (hrec : ∀ v, match parent v with
      | none => R v = 0 ∧ r v = 0
      | some p => R v = R p + weight v ∧ r v = max (r p) (weight v))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    ∀ (order : List (Fin n)) (labels : (Fin n → ℝ) × (Fin n → ℝ)),
      order.Pairwise (fun a b => rank a < rank b) →
      (∀ x, x ∉ order → labels.1 x = R x ∧ labels.2 x = r x) →
      ∀ x, (rootValueLoop parent weight order labels).val.1 x = R x ∧
        (rootValueLoop parent weight order labels).val.2 x = r x := by
  intro order
  induction order with
  | nil => intro labels hsort hprev x; exact hprev x (by simp)
  | cons v rest ih =>
    intro labels hsort hprev
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have hparent : ∀ p, parent v = some p → labels.1 p = R p ∧ labels.2 p = r p := by
      intro p hp
      apply hprev p
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have hbad := hrank p p hp
        omega
      · have hbad := hrank v p hp
        have hbad' := hhead p hm
        omega
    simp only [rootValueLoop, Comp.bind_val']
    apply ih _ htail
    intro x hx
    cases hp : parent v with
    | none =>
      have hv := hrec v
      rw [hp] at hv
      simp only [rootValueStep, Comp.bind_val', Comp.emit_val, hp, Comp.emitN_val]
      by_cases heq : x = v
      · subst x
        simp only [Function.update_self]
        exact ⟨hv.1.symm, hv.2.symm⟩
      · simp only [Function.update_of_ne heq]
        exact hprev x (by simp [heq, hx])
    | some p =>
      have hv := hrec v
      rw [hp] at hv
      have hpar := hparent p hp
      simp only [rootValueStep, Comp.bind_val', Comp.emit_val, hp, Comp.realAdd_val,
        Comp.realMax_val, Comp.emitN_val]
      by_cases heq : x = v
      · subst x
        simp only [Function.update_self, hpar.1, hpar.2]
        exact ⟨hv.1.symm, hv.2.symm⟩
      · simp only [Function.update_of_ne heq]
        exact hprev x (by simp [heq, hx])

/-- The physical root-distance and bottleneck obey the exact parent recurrences. -/
theorem canonicalRootValues_recurrence {G : Multigraph} (T : SpanningTree G) (root v : Fin G.n) :
    match treeParent T root v with
    | none => D_T T root v = 0 ∧ b_T T root v = 0
    | some p => D_T T root v = D_T T root p + canonicalParentWeight T root v ∧
        b_T T root v = max (b_T T root p) (canonicalParentWeight T root v) := by
  cases hp : treeParent T root v with
  | none =>
    have heq := (treeParent_eq_none_iff T root v).mp hp
    subst v
    exact ⟨D_T_self T root, b_T_self T root⟩
  | some p =>
    change D_T T root v = D_T T root p + canonicalParentWeight T root v ∧
      b_T T root v = max (b_T T root p) (canonicalParentWeight T root v)
    obtain ⟨e,he,hs,hedge,_,hpath⟩ := treeParent_some_spec T root v p hp
    have hw := canonicalParentWeight_eq_of_treeEdge T root v p e hp he hs
    rw [D_T_comm T root v, D_T_comm T root p, b_T_comm T root v, b_T_comm T root p, hw]
    constructor
    · unfold D_T
      rw [hpath, Multigraph.Walk.len]
      ring
    · unfold b_T
      rw [hpath, Multigraph.Walk.maxEdge, max_comm]

end SSSP.Outer

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local

/-- Compute root lengths and bottlenecks from a retained actual rooted tree and
a parent-first order. Preparation of the tree and order is accounted separately. -/
noncomputable def rootValuesFromOrder {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
    (rooted : RootedWeightedTree T root) (order : List (Fin G.n)) :
    Comp ((Fin G.n → ℝ) × (Fin G.n → ℝ)) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun z =>
  Comp.bind (Comp.emitN .arrayWrite (2 * G.n) ((fun _ => z), (fun _ => z))) fun labels =>
    rootValueLoop rooted.forest.parent rooted.weight order labels

theorem rootValuesFromOrder_correct {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
    (rooted : RootedWeightedTree T root) (order : List (Fin G.n))
    (hperm : order.Perm (List.finRange G.n))
    (hparent : ∀ v p, rooted.forest.parent v = some p → order.idxOf p < order.idxOf v) :
    ∀ v, (rootValuesFromOrder rooted order).val.1 v = D_T T root v ∧
      (rootValuesFromOrder rooted order).val.2 v = b_T T root v := by
  unfold rootValuesFromOrder
  simp only [Comp.bind_val', Comp.emit_val, Comp.emitN_val]
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange G.n)
  have hrec : ∀ v, match rooted.forest.parent v with
      | none => D_T T root v = 0 ∧ b_T T root v = 0
      | some p => D_T T root v = D_T T root p + rooted.weight v ∧
          b_T T root v = max (b_T T root p) (rooted.weight v) := by
    intro v
    rw [rooted.forest_eq, rooted.weight_eq]
    exact canonicalRootValues_recurrence T root v
  have hsort : order.Pairwise (fun a b => order.idxOf a < order.idxOf b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  exact rootValueLoop_correct rooted.forest.parent rooted.weight (D_T T root) (b_T T root) (fun v => by cases hp : rooted.forest.parent v <;> simpa only [hp] using hrec v)
    (fun v => order.idxOf v) hparent order ((fun _ => 0), (fun _ => 0)) hsort
    (fun x hn => False.elim (hn (hperm.mem_iff.mpr (List.mem_finRange x))))

theorem rootValuesFromOrder_cost {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
    (rooted : RootedWeightedTree T root) (order : List (Fin G.n))
    (hperm : order.Perm (List.finRange G.n)) :
    (rootValuesFromOrder rooted order).cost ≤ 12 * G.n + 1 := by
  have hh := rootValueLoop_cost rooted.forest.parent rooted.weight order
    ((fun _ => (0 : ℝ)), (fun _ => (0 : ℝ)))
  have hlen : order.length = G.n := by simpa only [List.length_finRange] using hperm.length_eq
  unfold rootValuesFromOrder
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.emitN_val, Comp.emitN_cost]
  omega

end SSSP.Outer
