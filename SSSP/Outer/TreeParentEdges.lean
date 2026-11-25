import SSSP.Outer.TreeEdgeWeights

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

noncomputable def scanTreeParentEdges (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) : List (Fin G.m) → Comp (Fin G.n → Option (Fin G.m))
  | [] => Comp.emitN .arrayWrite G.n (fun _ => none)
  | e :: es => Comp.bind (scanTreeParentEdges G parent es) fun weights =>
      Comp.bind (findOrientedTreeTarget G parent e) fun child =>
        Comp.bind (Comp.emit .branch child) fun child' =>
          match child' with
          | none => Comp.pure weights
          | some v => Comp.emit .arrayWrite (Function.update weights v (some e))

theorem scanTreeParentEdges_step (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (e : Fin G.m) (es : List (Fin G.m)) :
    (scanTreeParentEdges G parent (e :: es)).val =
      match orientedTreeTarget G parent e with
      | none => (scanTreeParentEdges G parent es).val
      | some v => Function.update (scanTreeParentEdges G parent es).val v (some e) := by
  simp only [scanTreeParentEdges, Comp.bind_val', Comp.emit_val, findOrientedTreeTarget_val]
  cases orientedTreeTarget G parent e <;> rfl

theorem scanTreeParentEdges_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) :
    (scanTreeParentEdges G parent es).cost ≤ G.n + 11 * es.length := by
  induction es with
  | nil => simp [scanTreeParentEdges]
  | cons e es ih =>
    have he := findOrientedTreeTarget_cost G parent e
    simp only [scanTreeParentEdges, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases h : (findOrientedTreeTarget G parent e).val <;>
      simp only [h, Comp.pure_cost, Comp.bind_cost', Comp.emit_cost] <;> omega

theorem scanTreeParentEdges_untouched (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) (v : Fin G.n)
    (hv : ∀ e ∈ es, orientedTreeTarget G parent e ≠ some v) :
    (scanTreeParentEdges G parent es).val v = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [scanTreeParentEdges_step]
    cases he : orientedTreeTarget G parent e with
    | none => exact ih (fun f hf => hv f (List.mem_cons_of_mem _ hf))
    | some u =>
      dsimp only
      have hne : v ≠ u := by intro h; subst v; exact hv e (List.mem_cons_self ..) he
      rw [Function.update_of_ne hne]
      exact ih (fun f hf => hv f (List.mem_cons_of_mem _ hf))

theorem scanTreeParentEdges_hit (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) (v : Fin G.n) (value : Option (Fin G.m))
    (hcorrect : ∀ e ∈ es, orientedTreeTarget G parent e = some v → some e = value)
    (hhit : ∃ e ∈ es, orientedTreeTarget G parent e = some v) :
    (scanTreeParentEdges G parent es).val v = value := by
  induction es with
  | nil => simpa using hhit
  | cons e es ih =>
    rw [scanTreeParentEdges_step]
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

theorem scanTreeParentEdges_correct {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (scanTreeParentEdges G (treeParent T root) T.edges.toList).val = treeParentEdge T root := by
  classical
  funext v
  by_cases hvr : v = root
  · subst v
    have hroot : treeParent T root root = none := (treeParent_eq_none_iff T root root).mpr rfl
    have ht : (scanTreeParentEdges G (treeParent T root) T.edges.toList).val root = none := by
      apply scanTreeParentEdges_untouched
      intro e he hh
      obtain ⟨p,hp,_⟩ := orientedTreeTarget_spec G (treeParent T root) e root hh
      rw [hroot] at hp
      cases hp
    rw [ht]
    unfold treeParentEdge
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
    apply scanTreeParentEdges_hit
    · intro f hf htarget
      obtain ⟨q,hq,hfstep⟩ := orientedTreeTarget_spec G (treeParent T root) f v htarget
      have hqp : q = p := Option.some.inj (hq.symm.trans hp)
      subst q
      have hfe := selected_edge_unique T v p hne f e (Finset.mem_toList.mp hf) he hfstep hstep
      subst f
      exact hedge.symm
    · refine ⟨e,Finset.mem_toList.mpr he,?_⟩
      apply orientedTreeTarget_of_parent G (treeParent T root) (rootedOfTree T root).depth
      · intro z q hz
        have hh := (rootedOfTree T root).depth_parent z q hz
        omega
      · exact hp
      · exact hstep

structure RootedEdgeTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) where
  forest : RootedTree G.n
  forest_eq : forest = rootedOfTree T root
  edge : Fin G.n → Option (Fin G.m)
  edge_eq : edge = treeParentEdge T root

noncomputable def buildRootedEdgeTree {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    Comp (RootedEdgeTree T root) := by
  let rooted := buildRootedTree T root
  let edges := scanTreeParentEdges G rooted.val.parent T.edges.toList
  have he : edges.val = treeParentEdge T root := by
    dsimp only [edges,rooted]
    rw [buildRootedTree_val]
    exact scanTreeParentEdges_correct T root
  exact { val := ⟨rooted.val,buildRootedTree_val T root,edges.val,he⟩
          trace := rooted.trace ++ edges.trace }

theorem buildRootedEdgeTree_cost {G : Multigraph} (T : SpanningTree G) (root : Fin G.n) :
    (buildRootedEdgeTree T root).cost ≤ 51 * G.n + 2 := by
  have hr := buildRootedTree_cost T root
  have he := scanTreeParentEdges_cost G (buildRootedTree T root).val.parent T.edges.toList
  simp only [Finset.length_toList] at he
  have hn : 1 ≤ G.n := by have := root.isLt; omega
  have ht := T.card_edges hn
  change ((buildRootedTree T root).trace ++
    (scanTreeParentEdges G (buildRootedTree T root).val.parent T.edges.toList).trace).length ≤ _
  rw [List.length_append]
  change (buildRootedTree T root).cost +
    (scanTreeParentEdges G (buildRootedTree T root).val.parent T.edges.toList).cost ≤ _
  omega

end SSSP.Outer
