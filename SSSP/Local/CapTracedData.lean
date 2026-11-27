import SSSP.Evaluation.Hierarchy
import SSSP.Primitives.StoredTopoRanks
import SSSP.Primitives.TreeVertexPass
import SSSP.Primitives.DirectedAdjacency

/-!
# Traced Arrays for Capping a Local Hierarchy (Lemma 5.13)

Traced passes used by `capLocalHierarchy` (`SSSP/Local/Substitution.lean`):

* `buildRetainedFlags`: one comparison per hierarchy node, `retained u ↔ leaf ∨ height u < c`;
* `buildMaxRetAnc`: a parent-first pass computing the maximal retained ancestor of every node;
* `filterTraced`, `mapTraced`: list filters / copies with one recorded operation per entry;
* `countMaxRetained`, `findRootTraced`: scans deciding the two capping cases;
* `retNodeEquiv`: dense numbering of retained nodes plus one new root, read from a packing;
* `collectRootChildArcs` + `buildTopoRanksOpt`: the light quotient between maximal retained
  subtrees and stored topological ranks of it.

Every returned value is the `.val` of the traced computation; spec functions appear only in
the correctness lemmas.
-/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

/-! ## Generic list scans -/

/-- Keep the entries whose flag is set, one read and at most one write per entry. -/
def filterTraced {α : Type} (p : α → Bool) : List α → Comp (List α)
  | [] => Comp.pure []
  | a :: rest =>
    Comp.bind (filterTraced p rest) fun acc =>
      Comp.bind (Comp.emit .arrayRead (p a)) fun b =>
        if b then Comp.emit .arrayWrite (a :: acc) else Comp.pure acc

@[simp] theorem filterTraced_val {α : Type} (p : α → Bool) (l : List α) :
    (filterTraced p l).val = l.filter p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [filterTraced, Comp.bind_val', Comp.emit_val]
    cases hp : p a <;> simp [hp, ih, List.filter_cons]

theorem filterTraced_cost {α : Type} (p : α → Bool) (l : List α) :
    (filterTraced p l).cost ≤ 2 * l.length := by
  induction l with
  | nil => simp [filterTraced]
  | cons a rest ih =>
    simp only [filterTraced, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.pure_cost, Comp.emit_cost] <;> omega

/-- Copy a list through `f`, one recorded write per entry. -/
def mapTraced {α β : Type} (f : α → β) : List α → Comp (List β)
  | [] => Comp.pure []
  | a :: rest =>
    Comp.bind (mapTraced f rest) fun acc => Comp.emit .arrayWrite (f a :: acc)

@[simp] theorem mapTraced_val {α β : Type} (f : α → β) (l : List α) :
    (mapTraced f l).val = l.map f := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [mapTraced, ih]

@[simp] theorem mapTraced_cost {α β : Type} (f : α → β) (l : List α) :
    (mapTraced f l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [mapTraced, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]

/-! ## Maximal retained ancestors -/

/-- Climb up `H.parent` to the maximal ancestor satisfying `retained`. -/
def maxRetAncOf {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (retained : Fin H.K → Prop) [DecidablePred retained]
    (u : Fin H.K) : Fin H.K :=
  match hp : H.parent u with
  | none => u
  | some p => if retained p then maxRetAncOf H retained p else u
termination_by H.depth u
decreasing_by
  have := H.depth_child u p hp; omega

theorem maxRetAncOf_none {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (retained : Fin H.K → Prop) [DecidablePred retained]
    (u : Fin H.K) (hu : H.parent u = none) : maxRetAncOf H retained u = u := by
  rw [maxRetAncOf]
  split
  · rfl
  · next p hp => rw [hu] at hp; cases hp

theorem maxRetAncOf_some {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (retained : Fin H.K → Prop) [DecidablePred retained]
    (u p : Fin H.K) (hu : H.parent u = some p) :
    maxRetAncOf H retained u = if retained p then maxRetAncOf H retained p else u := by
  conv_lhs => rw [maxRetAncOf]
  split
  · next h => rw [hu] at h; cases h
  · next q hq => rw [hu] at hq; cases hq; rfl

variable {phys : Multigraph} {D : StateGraph phys}

/-- Retained flag of one node: leaves are retained; internal nodes iff `height < c`. -/
noncomputable def retainedFlagStep (H : OrderedHierarchy D) (c : ℝ) (u : Fin H.K)
    (t : Fin H.K → Bool) : Comp (Fin H.K → Bool) :=
  Comp.bind (Comp.emit .arrayRead (H.isInternal u)) fun int =>
    Comp.bind (if int then Comp.realLt (H.height u) c else Comp.pure true) fun f =>
      Comp.emit .arrayWrite (Function.update t u f)

/-- Specification of the retained flags. -/
noncomputable def retainedFlagSpec (H : OrderedHierarchy D) (c : ℝ) (u : Fin H.K) : Bool :=
  if H.isInternal u then @decide (H.height u < c) (Classical.propDecidable _) else true

/-- All retained flags, one comparison per hierarchy node. -/
noncomputable def buildRetainedFlags (H : OrderedHierarchy D) (c : ℝ) : Comp (Fin H.K → Bool) :=
  runVertexPass (retainedFlagStep H c) (List.finRange H.K) (fun _ => true)

theorem buildRetainedFlags_val (H : OrderedHierarchy D) (c : ℝ) :
    (buildRetainedFlags H c).val = retainedFlagSpec H c := by
  unfold buildRetainedFlags
  apply runVertexPass_correct (retainedFlagStep H c) (fun _ _ => False) (retainedFlagSpec H c)
  · intro v t _
    unfold retainedFlagStep retainedFlagSpec
    cases h : H.isInternal v <;> simp [h, Comp.realLt]
  · intro v t z hz
    unfold retainedFlagStep
    cases h : H.isInternal v <;> simp [h, Function.update_of_ne hz]
  · exact fun d v h => h.elim
  · exact (List.pairwise_lt_finRange H.K).imp (fun h => h)
  · intro v hv; exact absurd (List.mem_finRange v) hv

theorem retainedFlagSpec_iff (H : OrderedHierarchy D) (c : ℝ) (u : Fin H.K) :
    retainedFlagSpec H c u = true ↔ (H.isInternal u = false ∨ H.height u < c) := by
  unfold retainedFlagSpec
  cases h : H.isInternal u <;> simp

theorem buildRetainedFlags_cost (H : OrderedHierarchy D) (c : ℝ) :
    (buildRetainedFlags H c).cost ≤ 3 * H.K := by
  unfold buildRetainedFlags
  have hc := runVertexPass_cost (retainedFlagStep H c) (fun _ => 3) (by
    intro v t
    unfold retainedFlagStep
    cases H.isInternal v <;> simp [Comp.realLt]) (List.finRange H.K) (fun _ => true)
  simpa [List.map_const', List.sum_replicate, mul_comm] using hc

/-- One parent-first step of the maximal-retained-ancestor pass. -/
def maxRetStep (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (u : Fin H.K)
    (t : Fin H.K → Fin H.K) : Comp (Fin H.K → Fin H.K) :=
  Comp.bind (Comp.emit .arrayRead (H.parent u)) fun p =>
    match p with
    | none => Comp.emit .arrayWrite (Function.update t u u)
    | some q =>
      Comp.bind (Comp.emit .arrayRead (retF q)) fun r =>
        if r then
          Comp.bind (Comp.emit .arrayRead (t q)) fun a => Comp.emit .arrayWrite (Function.update t u a)
        else Comp.emit .arrayWrite (Function.update t u u)

theorem maxRetStep_cost (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (u : Fin H.K)
    (t : Fin H.K → Fin H.K) : (maxRetStep H retF u t).cost ≤ 4 := by
  unfold maxRetStep
  cases H.parent u with
  | none => simp
  | some q => cases h : retF q <;> simp [h]

theorem maxRetStep_other (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (u : Fin H.K)
    (t : Fin H.K → Fin H.K) (z : Fin H.K) (hz : z ≠ u) : (maxRetStep H retF u t).val z = t z := by
  unfold maxRetStep
  cases H.parent u with
  | none => simp [Function.update_of_ne hz]
  | some q => cases h : retF q <;> simp [h, Function.update_of_ne hz]

/-- Maximal retained ancestors of all nodes from a constructed parent-first order. -/
noncomputable def buildMaxRetAnc (H : OrderedHierarchy D) (retF : Fin H.K → Bool) :
    Comp (Fin H.K → Fin H.K) :=
  Comp.bind (buildParentOrder H.parent H.depth (fun v p hp => by have := H.depth_child v p hp; omega))
    fun order => runVertexPass (maxRetStep H retF) order.vertices (fun u => u)

theorem buildMaxRetAnc_val (H : OrderedHierarchy D) (retF : Fin H.K → Bool)
    (retained : Fin H.K → Prop) [DecidablePred retained]
    (hret : ∀ u, retF u = true ↔ retained u) :
    (buildMaxRetAnc H retF).val = maxRetAncOf H retained := by
  unfold buildMaxRetAnc
  rw [Comp.bind_val']
  set order := (buildParentOrder H.parent H.depth
    (fun v p hp => by have := H.depth_child v p hp; omega)).val
  apply runVertexPass_correct (maxRetStep H retF) (fun d v => H.parent v = some d)
    (maxRetAncOf H retained)
  · intro v t hdep
    unfold maxRetStep
    cases hp : H.parent v with
    | none => simp [maxRetAncOf_none H retained v hp]
    | some q =>
      have htq := hdep q hp
      rw [maxRetAncOf_some H retained v q hp]
      cases hq : retF q
      · have hnq : ¬ retained q := fun h => by rw [(hret q).mpr h] at hq; cases hq
        simp [hnq, hq]
      · have hq' : retained q := (hret q).mp hq
        simp [hq', htq, hq]
  · exact fun v t z hz => maxRetStep_other H retF v t z hz
  · exact fun d v h => order.before v d h
  · exact parentOrder_sorted order
  · intro v hv; exact absurd (order.perm.mem_iff.mpr (List.mem_finRange v)) hv

theorem buildMaxRetAnc_cost (H : OrderedHierarchy D) (retF : Fin H.K → Bool) :
    (buildMaxRetAnc H retF).cost ≤ 25 * H.K + 1 := by
  unfold buildMaxRetAnc
  rw [Comp.bind_cost']
  have h1 := buildParentOrder_cost H.parent H.depth
    (fun v p hp => by have := H.depth_child v p hp; omega)
  set order := (buildParentOrder H.parent H.depth
    (fun v p hp => by have := H.depth_child v p hp; omega)).val
  have h2 := runVertexPass_cost (maxRetStep H retF) (fun _ => 4)
    (fun v t => maxRetStep_cost H retF v t) order.vertices (fun u => u)
  have hlen := parentOrder_length order
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen] at h2
  omega

/-! ## Case decisions -/

/-- Count the maximal retained nodes (retained, and the parent, if any, not retained). -/
def countMaxRetained (H : OrderedHierarchy D) (retF : Fin H.K → Bool) :
    List (Fin H.K) → Comp ℕ
  | [] => Comp.pure 0
  | u :: rest =>
    Comp.bind (countMaxRetained H retF rest) fun k =>
      Comp.bind (Comp.emit .arrayRead (retF u)) fun r =>
        if r then
          Comp.bind (Comp.emit .arrayRead (H.parent u)) fun p =>
            match p with
            | none => Comp.emit .wordAdd (k + 1)
            | some q =>
              Comp.bind (Comp.emit .arrayRead (retF q)) fun rq =>
                if rq then Comp.pure k else Comp.emit .wordAdd (k + 1)
        else Comp.pure k

/-- Boolean form of "maximal retained". -/
def isMaxRetFlag (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (u : Fin H.K) : Bool :=
  retF u && (match H.parent u with
    | none => true
    | some q => !retF q)

theorem countMaxRetained_val (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (l : List (Fin H.K)) :
    (countMaxRetained H retF l).val = (l.filter (isMaxRetFlag H retF)).length := by
  induction l with
  | nil => rfl
  | cons u rest ih =>
    rcases hpu : H.parent u with _ | q
    · cases hr : retF u <;>
        simp [countMaxRetained, isMaxRetFlag, List.filter_cons, hr, hpu, ih]
    · cases hr : retF u <;> cases hq : retF q <;>
        simp [countMaxRetained, isMaxRetFlag, List.filter_cons, hr, hpu, hq, ih]

theorem countMaxRetained_cost (H : OrderedHierarchy D) (retF : Fin H.K → Bool) (l : List (Fin H.K)) :
    (countMaxRetained H retF l).cost ≤ 4 * l.length := by
  induction l with
  | nil => simp [countMaxRetained]
  | cons u rest ih =>
    rcases hpu : H.parent u with _ | q
    · cases hr : retF u <;>
        simp [countMaxRetained, hr, hpu, Comp.bind_cost'] <;> omega
    · cases hr : retF u <;> cases hq : retF q <;>
        simp [countMaxRetained, hr, hpu, hq, Comp.bind_cost'] <;> omega

theorem countMaxRetained_eq_card (H : OrderedHierarchy D) (retF : Fin H.K → Bool)
    (retained : Fin H.K → Prop) (hret : ∀ u, retF u = true ↔ retained u)
    [DecidablePred (fun u : Fin H.K => retained u ∧ ∀ p : Fin H.K, H.parent u = some p → ¬ retained p)] :
    (countMaxRetained H retF (List.finRange H.K)).val =
      (Finset.univ.filter fun u : Fin H.K =>
        retained u ∧ ∀ p : Fin H.K, H.parent u = some p → ¬ retained p).card := by
  rw [countMaxRetained_val]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext u
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter,
    Finset.mem_univ, isMaxRetFlag, Bool.and_eq_true]
  rw [hret u]
  cases hp : H.parent u with
  | none => simp
  | some q =>
    simp only [Bool.not_eq_true', Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => by rw [(hret q).mpr h] at h2; cases h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      cases hq : retF q
      · rfl
      · exact absurd ((hret q).mp hq) h2

/-- Find the first root in a list of hierarchy nodes. -/
def findRootTraced (H : OrderedHierarchy D) : List (Fin H.K) → Comp (Option (Fin H.K))
  | [] => Comp.pure none
  | u :: rest =>
    Comp.bind (Comp.emit .arrayRead (H.parent u)) fun p =>
      match p with
      | none => Comp.pure (some u)
      | some _ => findRootTraced H rest

theorem findRootTraced_spec (H : OrderedHierarchy D) (l : List (Fin H.K)) :
    ∀ r, (findRootTraced H l).val = some r → H.parent r = none := by
  induction l with
  | nil => intro r h; cases h
  | cons u rest ih =>
    intro r h
    simp only [findRootTraced, Comp.bind_val', Comp.emit_val] at h
    cases hp : H.parent u with
    | none => rw [hp] at h; cases h; exact hp
    | some q => rw [hp] at h; exact ih r h

theorem findRootTraced_isSome (H : OrderedHierarchy D) (l : List (Fin H.K))
    (r : Fin H.K) (hr : r ∈ l) (hroot : H.parent r = none) :
    ((findRootTraced H l).val).isSome := by
  induction l with
  | nil => cases hr
  | cons u rest ih =>
    simp only [findRootTraced, Comp.bind_val', Comp.emit_val]
    cases hp : H.parent u with
    | none => rfl
    | some q =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [hroot] at hp; cases hp
      · exact ih hr'

theorem findRootTraced_cost (H : OrderedHierarchy D) (l : List (Fin H.K)) :
    (findRootTraced H l).cost ≤ l.length := by
  induction l with
  | nil => simp [findRootTraced]
  | cons u rest ih =>
    simp only [findRootTraced, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases H.parent u with
    | none => simp
    | some q => simp only; omega

/-! ## Dense numbering of retained nodes and the new root -/

/-- Retained nodes plus one fresh root, numbered by a stored packing of the retained list. -/
def retNodeEquiv {K : ℕ} (retained : Fin K → Prop) {vs : List (Fin K)}
    (hmem : ∀ u, u ∈ vs ↔ retained u) (hnd : vs.Nodup) (data : PackedVertexData vs) :
    ({ u : Fin K // retained u } ⊕ Unit) ≃ Fin (data.inverse.size + 1) :=
  (Equiv.sumCongr
    ((Equiv.subtypeEquivRight (fun u => (hmem u).symm)).trans (data.equivSubtype hnd))
    finOneEquiv.symm).trans finSumFinEquiv

/-! ## Light quotient on maximal retained subtrees -/

/-- For every arc of `D` of length `< c` between distinct maximal retained ancestors, record the
pair of their dense identifiers. -/
noncomputable def collectRootChildArcs (H : OrderedHierarchy D) (c : ℝ)
    (marr : Fin H.K → Fin H.K) {k : ℕ} (idx : Fin H.K → Fin k) :
    List (Fin D.M) → Comp (List (Fin k × Fin k))
  | [] => Comp.pure []
  | e :: rest =>
    Comp.bind (collectRootChildArcs H c marr idx rest) fun acc =>
      Comp.bind (Comp.emit .arrayRead (D.src e)) fun s =>
      Comp.bind (Comp.emit .arrayRead (D.dst e)) fun d =>
      Comp.bind (Comp.emit .arrayRead (marr (H.leaf s))) fun a =>
      Comp.bind (Comp.emit .arrayRead (marr (H.leaf d))) fun b =>
      Comp.bind (Comp.realLt (D.len e) c) fun light =>
      Comp.bind (Comp.emit .wordCmp (decide (a = b))) fun same =>
        if light && !same then Comp.emit .arrayWrite ((idx a, idx b) :: acc) else Comp.pure acc

/-- Specification predicate for a recorded quotient arc. -/
def rootChildArcSpec (H : OrderedHierarchy D) (c : ℝ) (marr : Fin H.K → Fin H.K)
    (e : Fin D.M) : Prop :=
  D.len e < c ∧ marr (H.leaf (D.src e)) ≠ marr (H.leaf (D.dst e))

theorem collectRootChildArcs_mem (H : OrderedHierarchy D) (c : ℝ)
    (marr : Fin H.K → Fin H.K) {k : ℕ} (idx : Fin H.K → Fin k) (l : List (Fin D.M))
    (x y : Fin k) :
    (x, y) ∈ (collectRootChildArcs H c marr idx l).val ↔
      ∃ e ∈ l, rootChildArcSpec H c marr e ∧
        idx (marr (H.leaf (D.src e))) = x ∧ idx (marr (H.leaf (D.dst e))) = y := by
  induction l with
  | nil => simp [collectRootChildArcs]
  | cons e rest ih =>
    simp only [collectRootChildArcs, Comp.bind_val', Comp.emit_val, Comp.realLt]
    by_cases hl : D.len e < c <;> by_cases hab : marr (H.leaf (D.src e)) = marr (H.leaf (D.dst e)) <;>
      simp [hl, hab, ih, rootChildArcSpec, List.mem_cons, Prod.mk.injEq] <;> try tauto
    all_goals
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact Or.inl ⟨⟨hl, hab⟩, rfl, rfl⟩
        · exact Or.inr h
      · rintro (⟨_, rfl, rfl⟩ | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h

theorem collectRootChildArcs_length (H : OrderedHierarchy D) (c : ℝ)
    (marr : Fin H.K → Fin H.K) {k : ℕ} (idx : Fin H.K → Fin k) (l : List (Fin D.M)) :
    (collectRootChildArcs H c marr idx l).val.length ≤ l.length := by
  induction l with
  | nil => simp [collectRootChildArcs]
  | cons e rest ih =>
    by_cases hl : D.len e < c <;>
      by_cases hab : marr (H.leaf (D.src e)) = marr (H.leaf (D.dst e)) <;>
      simp [collectRootChildArcs, Comp.realLt, hl, hab] <;> omega

theorem collectRootChildArcs_cost (H : OrderedHierarchy D) (c : ℝ)
    (marr : Fin H.K → Fin H.K) {k : ℕ} (idx : Fin H.K → Fin k) (l : List (Fin D.M)) :
    (collectRootChildArcs H c marr idx l).cost ≤ 7 * l.length := by
  induction l with
  | nil => simp [collectRootChildArcs]
  | cons e rest ih =>
    by_cases hl : D.len e < c <;>
      by_cases hab : marr (H.leaf (D.src e)) = marr (H.leaf (D.dst e)) <;>
      simp [collectRootChildArcs, Comp.realLt, hl, hab, Comp.bind_cost'] <;> omega

/-- Stored topological ranks without a supplied acyclicity certificate; ranks are certified
whenever the digraph is acyclic. -/
noncomputable def buildTopoRanksOpt (G : Digraph) : Comp (Fin G.k → ℕ) := by
  let run := topoSort G
  let order := run.val.getD (List.finRange G.k)
  have hperm : order.Perm (List.finRange G.k) := by
    cases h : run.val with
    | none => simp only [order, h, Option.getD_none]; exact List.Perm.refl _
    | some l => simp only [order, h, Option.getD_some]; exact (topoSort_sound G l h).1
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hmem : ∀ v, v ∈ order := fun v => hperm.mem_iff.mpr (List.mem_finRange v)
  let packing := packVertices order hnd
  exact ⟨fun v => (packing.val.identifier v (hmem v)).val, run.trace ++ packing.trace⟩

theorem buildTopoRanksOpt_lt (G : Digraph) (hdag : G.IsDAG) (u v : Fin G.k) (h : v ∈ G.adj u) :
    (buildTopoRanksOpt G).val u < (buildTopoRanksOpt G).val v := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (topoSort_complete_of_isDAG G hdag)
  have hsound := topoSort_sound G l hl
  unfold buildTopoRanksOpt
  dsimp only
  have hnd : l.Nodup := hsound.1.symm.nodup (List.nodup_finRange _)
  have key : ∀ (order : List (Fin G.k)) (horder : order = l) (hnd' : order.Nodup)
      (hmem : ∀ v, v ∈ order),
      ((packVertices order hnd').val.identifier u (hmem u)).val <
        ((packVertices order hnd').val.identifier v (hmem v)).val := by
    intro order horder hnd' hmem
    rw [PackedVertexData.identifier_idxOf _ hnd', PackedVertexData.identifier_idxOf _ hnd', horder]
    exact hsound.2 u v h
  exact key _ (by rw [hl]; rfl) _ _

theorem buildTopoRanksOpt_cost (G : Digraph) :
    (buildTopoRanksOpt G).cost ≤ 12 * G.k + 8 * G.l + 1 := by
  have ht := topoSort_cost_le G
  unfold buildTopoRanksOpt
  simp only [Comp.cost, List.length_append]
  change (topoSort G).cost + (packVertices _ _).cost ≤ _
  rw [packVertices_cost]
  have hlen : ((topoSort G).val.getD (List.finRange G.k)).length = G.k := by
    cases h : (topoSort G).val with
    | none => simp
    | some l => simpa using (topoSort_sound G l h).1.length_eq
  rw [hlen]
  omega

end SSSP.Local

namespace SSSP.Local

open SSSP.Primitives

/-- A digraph all of whose arcs lie in an acyclic relation is a DAG. -/
theorem digraph_isDAG_of_rel (G : Digraph) (R : Fin G.k → Fin G.k → Prop)
    (hedge : ∀ x y, y ∈ G.adj x → R x y) (hacyc : ∀ x, ¬ Relation.TransGen R x x) : G.IsDAG := by
  have hreach : ∀ {u w : Fin G.k} (q : G.Walk u w), Relation.ReflTransGen R u w := by
    intro u w q
    induction q with
    | nil _ => exact Relation.ReflTransGen.refl
    | cons h rest ih => exact Relation.ReflTransGen.head (hedge _ _ h) ih
  have hgen : ∀ {u w : Fin G.k} (q : G.Walk u w), u = w → q.edges = 0 := by
    intro u w q huw
    cases q with
    | nil _ => rfl
    | cons h rest =>
      subst huw
      exact absurd (Relation.TransGen.head' (hedge _ _ h) (hreach rest)) (hacyc _)
  exact fun v q => hgen q rfl

end SSSP.Local

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

/-! ## Cost helpers in the shapes used by `capLocalHierarchy_cost_le` -/

theorem filterTraced_finRange_cost {n : ℕ} (p : Fin n → Bool) :
    (filterTraced p (List.finRange n)).cost ≤ 2 * n := by
  simpa using filterTraced_cost p (List.finRange n)

theorem filterTraced_length_le {α : Type} (p : α → Bool) (l : List α) :
    (filterTraced p l).val.length ≤ l.length := by
  rw [filterTraced_val]; exact List.length_filter_le _ _

theorem packVertices_filter_cost {n : ℕ} (p : Fin n → Bool)
    (h : (filterTraced p (List.finRange n)).val.Nodup) :
    (packVertices (filterTraced p (List.finRange n)).val h).cost ≤ 6 * n := by
  rw [packVertices_cost]
  have := filterTraced_length_le p (List.finRange n)
  simp only [List.length_finRange] at this
  omega

theorem mapTraced_finRange_cost {α : Type} {n : ℕ} (f : Fin n → α) :
    (mapTraced f (List.finRange n)).cost ≤ n := by simp

theorem mapTraced_filter_cost {α β : Type} (f : α → β) (p : α → Bool) (l : List α) :
    (mapTraced f (filterTraced p l).val).cost ≤ l.length := by
  rw [mapTraced_cost]; exact filterTraced_length_le p l

variable {phys : Multigraph} {D : StateGraph phys}

theorem countMaxRetained_finRange_cost (H : OrderedHierarchy D) (retF : Fin H.K → Bool) :
    (countMaxRetained H retF (List.finRange H.K)).cost ≤ 4 * H.K := by
  simpa using countMaxRetained_cost H retF (List.finRange H.K)

theorem findRootTraced_finRange_cost (H : OrderedHierarchy D) :
    (findRootTraced H (List.finRange H.K)).cost ≤ H.K := by
  simpa using findRootTraced_cost H (List.finRange H.K)

theorem collectRootChildArcs_finRange_cost (H : OrderedHierarchy D) (c : ℝ)
    (marr : Fin H.K → Fin H.K) {k : ℕ} (idx : Fin H.K → Fin k) :
    (collectRootChildArcs H c marr idx (List.finRange D.M)).cost ≤ 7 * D.M := by
  simpa using collectRootChildArcs_cost H c marr idx (List.finRange D.M)

theorem rootChildGraph_cost (H : OrderedHierarchy D) (c : ℝ) (marr : Fin H.K → Fin H.K) :
    (buildDirectedGraph (n := H.K) Prod.fst Prod.snd
      (collectRootChildArcs H c marr id (List.finRange D.M)).val).cost ≤ H.K + 4 * D.M := by
  rw [buildDirectedGraph_cost]
  have := collectRootChildArcs_length H c marr id (List.finRange D.M)
  simp only [List.length_finRange] at this
  omega

theorem rootChildRanks_cost (H : OrderedHierarchy D) (c : ℝ) (marr : Fin H.K → Fin H.K) :
    (buildTopoRanksOpt (buildDirectedGraph (n := H.K) Prod.fst Prod.snd
      (collectRootChildArcs H c marr id (List.finRange D.M)).val).val).cost ≤
        12 * H.K + 8 * D.M + 1 := by
  have h := buildTopoRanksOpt_cost (buildDirectedGraph (n := H.K) Prod.fst Prod.snd
      (collectRootChildArcs H c marr id (List.finRange D.M)).val).val
  have hl := collectRootChildArcs_length H c marr id (List.finRange D.M)
  simp only [List.length_finRange] at hl
  change _ ≤ 12 * H.K + 8 * (collectRootChildArcs H c marr id (List.finRange D.M)).val.length + 1 at h
  omega

end SSSP.Local
