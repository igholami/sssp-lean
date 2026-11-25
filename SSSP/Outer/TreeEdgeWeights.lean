import SSSP.Outer.TreeRooting
import SSSP.Outer.TreeNetworkConstruction

/-! Orient selected tree edge weights using the actual rooted parent array. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

noncomputable def orientedTreeTarget (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (e : Fin G.m) : Option (Fin G.n) :=
  if parent (G.v e) = some (G.u e) then some (G.v e)
  else if parent (G.u e) = some (G.v e) then some (G.u e) else none

noncomputable def findOrientedTreeTarget (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (e : Fin G.m) : Comp (Option (Fin G.n)) :=
  Comp.bind (Comp.emit .arrayRead (G.u e)) fun x =>
    Comp.bind (Comp.emit .arrayRead (G.v e)) fun y =>
      Comp.bind (Comp.emit .arrayRead (parent y)) fun py =>
        Comp.bind (Comp.emit .wordCmp (decide (py = some x))) fun first =>
          Comp.bind (Comp.emit .branch first) fun first' =>
            if first' then Comp.pure (some y) else
              Comp.bind (Comp.emit .arrayRead (parent x)) fun px =>
                Comp.bind (Comp.emit .wordCmp (decide (px = some y))) fun second =>
                  Comp.bind (Comp.emit .branch second) fun second' =>
                    Comp.pure (if second' then some x else none)

@[simp] theorem findOrientedTreeTarget_val (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (e : Fin G.m) :
    (findOrientedTreeTarget G parent e).val = orientedTreeTarget G parent e := by
  simp only [findOrientedTreeTarget, orientedTreeTarget, Comp.bind_val', Comp.emit_val,
    Comp.pure_val]
  by_cases h1 : parent (G.v e) = some (G.u e) <;>
    by_cases h2 : parent (G.u e) = some (G.v e) <;> simp [h1,h2]

theorem findOrientedTreeTarget_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (e : Fin G.m) :
    (findOrientedTreeTarget G parent e).cost ≤ 8 := by
  by_cases h1 : parent (G.v e) = some (G.u e) <;>
    by_cases h2 : parent (G.u e) = some (G.v e) <;>
      simp [findOrientedTreeTarget, h1, h2, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.pure_cost]

noncomputable def scanTreeEdgeWeights (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) : List (Fin G.m) → Comp (Fin G.n → ℝ)
  | [] => Comp.emitN .realZero G.n (fun _ => 0)
  | e :: es => Comp.bind (scanTreeEdgeWeights G parent es) fun weights =>
      Comp.bind (findOrientedTreeTarget G parent e) fun child =>
        Comp.bind (Comp.emit .branch child) fun child' =>
          match child' with
          | none => Comp.pure weights
          | some v => Comp.bind (Comp.emit .realCopy (G.w e)) fun weight =>
              Comp.emit .arrayWrite (Function.update weights v weight)

theorem scanTreeEdgeWeights_step (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (e : Fin G.m) (es : List (Fin G.m)) :
    (scanTreeEdgeWeights G parent (e :: es)).val =
      match orientedTreeTarget G parent e with
      | none => (scanTreeEdgeWeights G parent es).val
      | some v => Function.update (scanTreeEdgeWeights G parent es).val v (G.w e) := by
  simp only [scanTreeEdgeWeights, Comp.bind_val', Comp.emit_val, findOrientedTreeTarget_val]
  cases orientedTreeTarget G parent e <;> rfl

theorem scanTreeEdgeWeights_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) :
    (scanTreeEdgeWeights G parent es).cost ≤ G.n + 11 * es.length := by
  induction es with
  | nil => simp [scanTreeEdgeWeights]
  | cons e es ih =>
    have he := findOrientedTreeTarget_cost G parent e
    simp only [scanTreeEdgeWeights, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases h : (findOrientedTreeTarget G parent e).val <;>
      simp only [h, Comp.pure_cost, Comp.bind_cost', Comp.emit_cost] <;> omega

theorem scanTreeEdgeWeights_untouched (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) (v : Fin G.n)
    (hv : ∀ e ∈ es, orientedTreeTarget G parent e ≠ some v) :
    (scanTreeEdgeWeights G parent es).val v = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [scanTreeEdgeWeights_step]
    cases he : orientedTreeTarget G parent e with
    | none => exact ih (fun f hf => hv f (List.mem_cons_of_mem _ hf))
    | some u =>
      dsimp only
      have hne : v ≠ u := by intro h; subst v; exact hv e (List.mem_cons_self ..) he
      rw [Function.update_of_ne hne]
      exact ih (fun f hf => hv f (List.mem_cons_of_mem _ hf))

theorem scanTreeEdgeWeights_hit (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) (v : Fin G.n) (value : ℝ)
    (hcorrect : ∀ e ∈ es, orientedTreeTarget G parent e = some v → G.w e = value)
    (hhit : ∃ e ∈ es, orientedTreeTarget G parent e = some v) :
    (scanTreeEdgeWeights G parent es).val v = value := by
  induction es with
  | nil => simpa using hhit
  | cons e es ih =>
    rw [scanTreeEdgeWeights_step]
    by_cases he : orientedTreeTarget G parent e = some v
    · rw [he]
      dsimp only
      rw [Function.update_self]
      exact hcorrect e (List.mem_cons_self ..) he
    · have htail : ∃ f ∈ es, orientedTreeTarget G parent f = some v := by
        obtain ⟨f,hf,ht⟩ := hhit
        rcases List.mem_cons.mp hf with rfl | hf
        · exact False.elim (he ht)
        · exact ⟨f,hf,ht⟩
      have hi := ih (fun f hf => hcorrect f (List.mem_cons_of_mem _ hf)) htail
      cases ht : orientedTreeTarget G parent e with
      | none => exact hi
      | some u =>
        dsimp only
        have hne : v ≠ u := by intro h; subst v; exact he ht
        rw [Function.update_of_ne hne]
        exact hi

theorem orientedTreeTarget_spec (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (e : Fin G.m) (v : Fin G.n) (hv : orientedTreeTarget G parent e = some v) :
    ∃ p, parent v = some p ∧ G.EdgeStep v p e := by
  unfold orientedTreeTarget at hv
  split_ifs at hv with h1 h2
  · cases hv
    exact ⟨G.u e,h1,Or.inr ⟨rfl,rfl⟩⟩
  · cases hv
    exact ⟨G.v e,h2,Or.inl ⟨rfl,rfl⟩⟩

theorem orientedTreeTarget_of_parent (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (rank : Fin G.n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (e : Fin G.m) (v p : Fin G.n) (hp : parent v = some p) (he : G.EdgeStep v p e) :
    orientedTreeTarget G parent e = some v := by
  have hnot : parent p ≠ some v := by
    intro h
    have h1 := hrank v p hp
    have h2 := hrank p v h
    omega
  rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [orientedTreeTarget, h1, h2, hnot, ↓reduceIte, hp]
  · simp only [orientedTreeTarget, h1, h2, hp, ↓reduceIte]

private theorem selected_edge_unique {G : Multigraph} (T : SpanningTree G)
    (x y : Fin G.n) (hxy : x ≠ y) (e f : Fin G.m)
    (he : e ∈ T.edges) (hf : f ∈ T.edges) (hse : G.EdgeStep x y e) (hsf : G.EdgeStep x y f) : e = f := by
  have hne : (Multigraph.Walk.cons e hse (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support, List.nodup_cons, List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have hnf : (Multigraph.Walk.cons f hsf (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support, List.nodup_cons, List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have h1 := treePath_unique T (.cons e hse (.nil y)) hne ⟨he,trivial⟩
  have h2 := treePath_unique T (.cons f hsf (.nil y)) hnf ⟨hf,trivial⟩
  have hh := congrArg (Multigraph.Walk.edgeList G) (h1.trans h2.symm)
  simpa only [Multigraph.Walk.edgeList, List.cons.injEq, and_true] using hh

noncomputable def canonicalParentWeight {G : Multigraph} (T : SpanningTree G) (root v : Fin G.n) : ℝ :=
  match treeParentEdge T root v with | none => 0 | some e => G.w e

theorem canonicalParentWeight_nonneg {G : Multigraph} (T : SpanningTree G) (root v : Fin G.n) :
    0 ≤ canonicalParentWeight T root v := by
  unfold canonicalParentWeight
  cases treeParentEdge T root v with
  | none => exact le_refl _
  | some e => exact G.w_nonneg e

theorem scanTreeEdgeWeights_correct {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (scanTreeEdgeWeights G (treeParent T root) T.edges.toList).val = canonicalParentWeight T root := by
  classical
  funext v
  by_cases hvr : v = root
  · subst v
    have hroot : treeParent T root root = none := (treeParent_eq_none_iff T root root).mpr rfl
    have ht : (scanTreeEdgeWeights G (treeParent T root) T.edges.toList).val root = 0 := by
      apply scanTreeEdgeWeights_untouched
      intro e he hh
      obtain ⟨p,hp,_⟩ := orientedTreeTarget_spec G (treeParent T root) e root hh
      rw [hroot] at hp
      cases hp
    rw [ht]
    unfold canonicalParentWeight treeParentEdge
    rw [treePath_self]
  · have hsome : (treeParent T root v).isSome := by
      cases hp : treeParent T root v with
      | none => exact False.elim (hvr ((treeParent_eq_none_iff T root v).mp hp))
      | some p => trivial
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨e,he,hstep,hedge,_,_⟩ := treeParent_some_spec T root v p hp
    have hne : v ≠ p := by
      intro h
      subst p
      have hh := (rootedOfTree T root).depth_parent v v hp
      omega
    apply scanTreeEdgeWeights_hit
    · intro f hf htarget
      obtain ⟨q,hq,hfstep⟩ := orientedTreeTarget_spec G (treeParent T root) f v htarget
      have hqp : q = p := Option.some.inj (hq.symm.trans hp)
      subst q
      have hfe := selected_edge_unique T v p hne f e (Finset.mem_toList.mp hf) he hfstep hstep
      subst f
      simp only [canonicalParentWeight, hedge]
    · refine ⟨e,Finset.mem_toList.mpr he,?_⟩
      apply orientedTreeTarget_of_parent G (treeParent T root) (rootedOfTree T root).depth
      · intro z q hz
        have hh := (rootedOfTree T root).depth_parent z q hz
        omega
      · exact hp
      · exact hstep

theorem canonicalParentWeight_eq_of_treeEdge {G : Multigraph} (T : SpanningTree G)
    (root v p : Fin G.n) (e : Fin G.m) (hp : treeParent T root v = some p)
    (he : e ∈ T.edges) (hstep : G.EdgeStep v p e) : canonicalParentWeight T root v = G.w e := by
  obtain ⟨f,hf,hfstep,hfedge,_,_⟩ := treeParent_some_spec T root v p hp
  have hne : v ≠ p := by
    intro h
    subst p
    have hh := (rootedOfTree T root).depth_parent v v hp
    omega
  have hfe := selected_edge_unique T v p hne f e hf he hfstep hstep
  subst f
  simp only [canonicalParentWeight,hfedge]

structure RootedWeightedTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) where
  forest : RootedTree G.n
  forest_eq : forest = rootedOfTree T root
  weight : Fin G.n → ℝ
  weight_eq : weight = canonicalParentWeight T root

noncomputable def buildRootedWeightedTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    Comp (RootedWeightedTree T root) := by
  let rooted := buildRootedTree T root
  let weights := scanTreeEdgeWeights G rooted.val.parent T.edges.toList
  have hf := buildRootedTree_val T root
  have hw : weights.val = canonicalParentWeight T root := by
    dsimp only [weights,rooted]
    rw [buildRootedTree_val]
    exact scanTreeEdgeWeights_correct T root
  exact { val := ⟨rooted.val,hf,weights.val,hw⟩
          trace := rooted.trace ++ weights.trace }

theorem buildRootedWeightedTree_cost {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (buildRootedWeightedTree T root).cost ≤ 51 * G.n + 2 := by
  have hr := buildRootedTree_cost T root
  have hw := scanTreeEdgeWeights_cost G (buildRootedTree T root).val.parent T.edges.toList
  simp only [Finset.length_toList] at hw
  have hn : 1 ≤ G.n := by have := root.isLt; omega
  have ht := T.card_edges hn
  change ((buildRootedTree T root).trace ++
    (scanTreeEdgeWeights G (buildRootedTree T root).val.parent T.edges.toList).trace).length ≤ _
  rw [List.length_append]
  change (buildRootedTree T root).cost +
    (scanTreeEdgeWeights G (buildRootedTree T root).val.parent T.edges.toList).cost ≤ _
  omega

noncomputable def treeBottleneck (G : Multigraph) (T : SpanningTree G) (root : Fin G.n)
    (seed : Fin G.n → WithTop ℝ) : Comp (Fin G.n → WithTop ℝ) :=
  Comp.bind (buildRootedWeightedTree T root) fun rooted =>
    buildAndPropagateTree rooted.forest rooted.weight
      (fun v => by rw [rooted.weight_eq]; exact canonicalParentWeight_nonneg T root v) seed

theorem treeBottleneck_cost {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (seed : Fin G.n → WithTop ℝ) : (treeBottleneck G T root seed).cost ≤ 103 * G.n + 4 := by
  let rooted := (buildRootedWeightedTree T root).val
  have hr := buildRootedWeightedTree_cost T root
  have hs := buildAndPropagateTree_cost rooted.forest rooted.weight
    (fun v => by rw [rooted.weight_eq]; exact canonicalParentWeight_nonneg T root v) seed
  unfold treeBottleneck
  simp only [Comp.bind_cost']
  change (buildRootedWeightedTree T root).cost + (buildAndPropagateTree rooted.forest rooted.weight _ seed).cost ≤ _
  omega

end SSSP.Outer
