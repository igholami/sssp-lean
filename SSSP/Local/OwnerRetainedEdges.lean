import SSSP.Outer.TreeParentEdges
import SSSP.Local.OwnerDecompositionConstruction

/-! Mark cut edges by their child vertices, using an array of tree size. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

private theorem selectedEdge_unique {G : Multigraph} (T : SpanningTree G)
    (x y : Fin G.n) (hxy : x ≠ y) (e f : Fin G.m)
    (he : e ∈ T.edges) (hf : f ∈ T.edges) (hse : G.EdgeStep x y e) (hsf : G.EdgeStep x y f) : e = f := by
  have hne : (Multigraph.Walk.cons e hse (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have hnf : (Multigraph.Walk.cons f hsf (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have h1 := treePath_unique T (.cons e hse (.nil y)) hne ⟨he,trivial⟩
  have h2 := treePath_unique T (.cons f hsf (.nil y)) hnf ⟨hf,trivial⟩
  have hh := congrArg (Multigraph.Walk.edgeList G) (h1.trans h2.symm)
  simpa only [Multigraph.Walk.edgeList,List.cons.injEq,and_true] using hh

theorem orientedTarget_total {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    {e : Fin G.m} (he : e ∈ T.edges) :
    ∃ v, orientedTreeTarget G (treeParent T root) e = some v := by
  have hs : G.EdgeStep (G.u e) (G.v e) e := Or.inl ⟨rfl,rfl⟩
  obtain hp | hp := rootedOfTree_edge_orient T root he hs
  · refine ⟨G.u e,?_⟩
    apply orientedTreeTarget_of_parent G _ (rootedOfTree T root).depth _ e _ _ hp hs
    intro v p h
    have hh := (rootedOfTree T root).depth_parent v p h
    omega
  · refine ⟨G.v e,?_⟩
    apply orientedTreeTarget_of_parent G _ (rootedOfTree T root).depth _ e _ _ hp (G.edgeStep_symm hs)
    intro v p h
    have hh := (rootedOfTree T root).depth_parent v p h
    omega

theorem orientedTarget_injective {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    {e f : Fin G.m} (he : e ∈ T.edges) (hf : f ∈ T.edges) {v : Fin G.n}
    (hev : orientedTreeTarget G (treeParent T root) e = some v)
    (hfv : orientedTreeTarget G (treeParent T root) f = some v) : e = f := by
  obtain ⟨p,hp,hse⟩ := orientedTreeTarget_spec G _ e v hev
  obtain ⟨q,hq,hsf⟩ := orientedTreeTarget_spec G _ f v hfv
  have hqp : q = p := Option.some.inj (hq.symm.trans hp)
  subst q
  have hne : v ≠ p := by
    intro h; subst p
    have hh := (rootedOfTree T root).depth_parent v v hp
    omega
  exact selectedEdge_unique T v p hne e f he hf hse hsf

noncomputable def collectCutChildren (G : Multigraph) (parent : Fin G.n → Option (Fin G.n)) :
    List (Fin G.m) → Comp (List (Fin G.n))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (collectCutChildren G parent rest) fun children =>
      Comp.bind (findOrientedTreeTarget G parent e) fun child =>
        match child with
        | none => Comp.pure children
        | some v => Comp.emit .arrayWrite (v :: children)

theorem collectCutChildren_val (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (cuts : List (Fin G.m)) :
    (collectCutChildren G parent cuts).val = cuts.filterMap (orientedTreeTarget G parent) := by
  induction cuts with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectCutChildren,Comp.bind_val',findOrientedTreeTarget_val,ih,List.filterMap_cons]
    cases orientedTreeTarget G parent e <;> rfl

theorem collectCutChildren_cost (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (cuts : List (Fin G.m)) : (collectCutChildren G parent cuts).cost ≤ 9 * cuts.length := by
  induction cuts with
  | nil => simp [collectCutChildren]
  | cons e rest ih =>
    have hc := findOrientedTreeTarget_cost G parent e
    simp only [collectCutChildren,Comp.bind_cost',List.length_cons]
    cases h : (findOrientedTreeTarget G parent e).val <;>
      simp only [h,Comp.pure_cost,Comp.emit_cost] <;> omega

noncomputable def buildCutChildFlags (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (cuts : List (Fin G.m)) : Comp (Fin G.n → Bool) :=
  Comp.bind (collectCutChildren G parent cuts) buildMembershipFlags

theorem buildCutChildFlags_val (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (cuts : List (Fin G.m)) (v : Fin G.n) :
    (buildCutChildFlags G parent cuts).val v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G parent e = some v := by
  simp only [buildCutChildFlags,Comp.bind_val',buildMembershipFlags_val,decide_eq_true_eq,
    collectCutChildren_val,List.mem_filterMap]

theorem buildCutChildFlags_cost (G : Multigraph) (parent : Fin G.n → Option (Fin G.n))
    (cuts : List (Fin G.m)) : (buildCutChildFlags G parent cuts).cost ≤ G.n + 10 * cuts.length := by
  have hc := collectCutChildren_cost G parent cuts
  have hf := buildMembershipFlags_cost (collectCutChildren G parent cuts).val
  have hl : (collectCutChildren G parent cuts).val.length ≤ cuts.length := by
    rw [collectCutChildren_val]
    exact List.length_filterMap_le _ _
  simp only [buildCutChildFlags,Comp.bind_cost']
  omega

def prependUnless {α : Type} (cut : Bool) (e : α) (kept : List α) : Comp (List α) :=
  if cut then Comp.pure kept else Comp.emit .arrayWrite (e :: kept)

@[simp] theorem prependUnless_val {α : Type} (cut : Bool) (e : α) (kept : List α) :
    (prependUnless cut e kept).val = if cut then kept else e :: kept := by
  cases cut <;> rfl

theorem prependUnless_cost {α : Type} (cut : Bool) (e : α) (kept : List α) :
    (prependUnless cut e kept).cost ≤ 1 := by
  cases cut <;> simp [prependUnless]

noncomputable def retainSelectedEdges (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) :
    List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (retainSelectedEdges G parent flags rest) fun kept =>
      Comp.bind (findOrientedTreeTarget G parent e) fun child =>
        match child with
        | none => Comp.emit .arrayWrite (e :: kept)
        | some v => Comp.bind (Comp.emit .arrayRead (flags v)) fun cut =>
            prependUnless cut e kept

theorem retainSelectedEdges_val (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) (edges : List (Fin G.m)) :
    (retainSelectedEdges G parent flags edges).val = edges.filter (fun e =>
      match orientedTreeTarget G parent e with | none => true | some v => !flags v) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [retainSelectedEdges,Comp.bind_val',findOrientedTreeTarget_val,ih,List.filter_cons]
    cases h : orientedTreeTarget G parent e with
    | none => simp only [Comp.emit_val,↓reduceIte]
    | some v =>
      simp only [Comp.bind_val',Comp.emit_val,prependUnless_val]
      by_cases hf : flags v = true <;> simp [hf]

theorem retainSelectedEdges_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) (edges : List (Fin G.m)) :
    (retainSelectedEdges G parent flags edges).cost ≤ 10 * edges.length := by
  induction edges with
  | nil => simp [retainSelectedEdges]
  | cons e rest ih =>
    have hc := findOrientedTreeTarget_cost G parent e
    simp only [retainSelectedEdges,Comp.bind_cost',List.length_cons]
    cases h : (findOrientedTreeTarget G parent e).val with
    | none => simp only [h,Comp.emit_cost]; omega
    | some v =>
      simp only [h,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      have hk := prependUnless_cost (flags v) e (retainSelectedEdges G parent flags rest).val
      omega

theorem retainedEdge_test {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (cuts : List (Fin G.m)) (hcuts : ∀ e ∈ cuts, e ∈ T.edges)
    (flags : Fin G.n → Bool) (hflags : ∀ v, flags v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G (treeParent T root) e = some v)
    {e : Fin G.m} (he : e ∈ T.edges) :
    (match orientedTreeTarget G (treeParent T root) e with | none => true | some v => !flags v) =
      decide (e ∉ cuts) := by
  obtain ⟨v,hv⟩ := orientedTarget_total T root he
  rw [hv]
  have hf : flags v = true ↔ e ∈ cuts := by
    rw [hflags v]
    constructor
    · rintro ⟨f,hfc,hfv⟩
      have hfe := orientedTarget_injective T root (hcuts f hfc) he hfv hv
      simpa only [hfe] using hfc
    · intro hc
      exact ⟨e,hc,hv⟩
  cases h : flags v <;> simp_all

theorem retainSelectedEdges_correct {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (cuts : List (Fin G.m)) (hcuts : ∀ e ∈ cuts, e ∈ T.edges)
    (flags : Fin G.n → Bool) (hflags : ∀ v, flags v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G (treeParent T root) e = some v) :
    (retainSelectedEdges G (treeParent T root) flags T.edges.toList).val =
      T.edges.toList.filter (fun e => decide (e ∉ cuts)) := by
  rw [retainSelectedEdges_val]
  apply List.filter_congr
  intro e he
  exact retainedEdge_test T root cuts hcuts flags hflags (Finset.mem_toList.mp he)

noncomputable def buildRetainedTreeEdges {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges) :
    Comp {es : List (Fin G.m) // es.Nodup ∧ es.toFinset = T.edges \ cuts.toFinset} := by
  let flagRun := buildCutChildFlags G rooted.forest.parent cuts
  let flags : {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v} :=
    ⟨flagRun.val,buildCutChildFlags_val G rooted.forest.parent cuts⟩
  exact Comp.bind (⟨flags,flagRun.trace⟩ : Comp {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v}) fun bits => by
    rcases bits with ⟨raw,rawspec⟩
    let run := retainSelectedEdges G rooted.forest.parent raw T.edges.toList
    have hp : rooted.forest.parent = treeParent T root := congrArg RootedTree.parent rooted.forest_eq
    have hbits : ∀ v, raw v = true ↔
        ∃ e ∈ cuts, orientedTreeTarget G (treeParent T root) e = some v := by
      simpa only [hp] using rawspec
    have hv : run.val = T.edges.toList.filter (fun e => decide (e ∉ cuts)) := by
      dsimp only [run]
      rw [hp]
      exact retainSelectedEdges_correct T root cuts hcuts raw hbits
    have hnd : run.val.Nodup := by
      rw [hv]
      exact (Finset.nodup_toList T.edges).filter _
    have hset : run.val.toFinset = T.edges \ cuts.toFinset := by
      rw [hv]
      ext e
      simp
    exact ⟨⟨run.val,hnd,hset⟩,run.trace⟩

theorem buildRetainedTreeEdges_cost {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges) :
    (buildRetainedTreeEdges T root rooted cuts hcuts).cost ≤ 11 * G.n + 10 * cuts.length := by
  have hf := buildCutChildFlags_cost G rooted.forest.parent cuts
  have hs := retainSelectedEdges_cost G rooted.forest.parent
    (buildCutChildFlags G rooted.forest.parent cuts).val T.edges.toList
  have hn : 1 ≤ G.n := by have hh := root.isLt; omega
  have ht := T.card_edges hn
  simp only [Finset.length_toList] at hs
  unfold buildRetainedTreeEdges
  rw [Comp.bind_cost']
  change (buildCutChildFlags G rooted.forest.parent cuts).cost +
    (retainSelectedEdges G rooted.forest.parent
      (buildCutChildFlags G rooted.forest.parent cuts).val T.edges.toList).cost ≤ _
  omega


def writeTreePartition {α : Type} (cut : Bool) (e : α) (out : List α × List α) : Comp (List α × List α) :=
  Comp.emit .arrayWrite (if cut then (out.1,e :: out.2) else (e :: out.1,out.2))

noncomputable def partitionSelectedEdges (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) :
    List (Fin G.m) → Comp (List (Fin G.m) × List (Fin G.m))
  | [] => Comp.pure ([],[])
  | e :: rest => Comp.bind (partitionSelectedEdges G parent flags rest) fun out =>
      Comp.bind (findOrientedTreeTarget G parent e) fun child =>
        match child with
        | none => writeTreePartition false e out
        | some v => Comp.bind (Comp.emit .arrayRead (flags v)) fun cut => writeTreePartition cut e out

theorem partitionSelectedEdges_val (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) (edges : List (Fin G.m)) :
    (partitionSelectedEdges G parent flags edges).val =
      (edges.filter (fun e => match orientedTreeTarget G parent e with | none => true | some v => !flags v),
       edges.filter (fun e => match orientedTreeTarget G parent e with | none => false | some v => flags v)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [partitionSelectedEdges,Comp.bind_val',findOrientedTreeTarget_val,ih,List.filter_cons]
    cases h : orientedTreeTarget G parent e with
    | none => simp [writeTreePartition]
    | some v =>
      simp only [Comp.bind_val',Comp.emit_val,writeTreePartition]
      by_cases hf : flags v = true <;> simp [hf]

theorem partitionSelectedEdges_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (flags : Fin G.n → Bool) (edges : List (Fin G.m)) :
    (partitionSelectedEdges G parent flags edges).cost ≤ 10 * edges.length := by
  induction edges with
  | nil => simp [partitionSelectedEdges]
  | cons e rest ih =>
    have hc := findOrientedTreeTarget_cost G parent e
    simp only [partitionSelectedEdges,Comp.bind_cost',List.length_cons]
    cases h : (findOrientedTreeTarget G parent e).val with
    | none => simp only [writeTreePartition,Comp.emit_cost]; omega
    | some v => simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,writeTreePartition]; omega

structure OwnerTreePartition {G : Multigraph} (T : SpanningTree G) (cuts : List (Fin G.m)) where
  retained : List (Fin G.m)
  retained_nodup : retained.Nodup
  retained_spec : retained.toFinset = T.edges \ cuts.toFinset
  cutList : List (Fin G.m)
  cutList_nodup : cutList.Nodup
  cutList_spec : cutList.toFinset = cuts.toFinset

noncomputable def buildOwnerTreePartition {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges) : Comp (OwnerTreePartition T cuts) := by
  let flagRun := buildCutChildFlags G rooted.forest.parent cuts
  let flags : {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v} :=
    ⟨flagRun.val,buildCutChildFlags_val G rooted.forest.parent cuts⟩
  exact Comp.bind (⟨flags,flagRun.trace⟩ : Comp {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v}) fun bits => by
    rcases bits with ⟨raw,rawspec⟩
    let run := partitionSelectedEdges G rooted.forest.parent raw T.edges.toList
    have hp : rooted.forest.parent = treeParent T root := congrArg RootedTree.parent rooted.forest_eq
    have hbits : ∀ v, raw v = true ↔
        ∃ e ∈ cuts, orientedTreeTarget G (treeParent T root) e = some v := by
      simpa only [hp] using rawspec
    have hval := partitionSelectedEdges_val G rooted.forest.parent raw T.edges.toList
    have hkeep : run.val.1 = T.edges.toList.filter (fun e => decide (e ∉ cuts)) := by
      rw [show run.val.1 = _ from congrArg Prod.fst hval]
      simp only [hp]
      apply List.filter_congr
      intro e he
      exact retainedEdge_test T root cuts hcuts raw hbits (Finset.mem_toList.mp he)
    have hcut : run.val.2 = T.edges.toList.filter (fun e => decide (e ∈ cuts)) := by
      rw [show run.val.2 = _ from congrArg Prod.snd hval]
      simp only [hp]
      apply List.filter_congr
      intro e he
      have heT := Finset.mem_toList.mp he
      obtain ⟨v,hv⟩ := orientedTarget_total T root heT
      have ht := retainedEdge_test T root cuts hcuts raw hbits heT
      rw [hv] at ht ⊢
      by_cases hm : e ∈ cuts <;> cases hf : raw v <;> simp_all
    exact ⟨{
      retained := run.val.1
      retained_nodup := by rw [hkeep]; exact (Finset.nodup_toList T.edges).filter _
      retained_spec := by rw [hkeep]; ext e; simp
      cutList := run.val.2
      cutList_nodup := by rw [hcut]; exact (Finset.nodup_toList T.edges).filter _
      cutList_spec := by
        rw [hcut]
        ext e
        simp only [List.mem_toFinset,List.mem_filter,Finset.mem_toList,decide_eq_true_eq]
        exact ⟨fun h => h.2,fun h => ⟨hcuts e h,h⟩⟩
    },run.trace⟩

theorem buildOwnerTreePartition_cost {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges) :
    (buildOwnerTreePartition T root rooted cuts hcuts).cost ≤ 11 * G.n + 10 * cuts.length := by
  have hf := buildCutChildFlags_cost G rooted.forest.parent cuts
  have hs := partitionSelectedEdges_cost G rooted.forest.parent
    (buildCutChildFlags G rooted.forest.parent cuts).val T.edges.toList
  have hn : 1 ≤ G.n := by have hh := root.isLt; omega
  have ht := T.card_edges hn
  simp only [Finset.length_toList] at hs
  unfold buildOwnerTreePartition
  rw [Comp.bind_cost']
  change (buildCutChildFlags G rooted.forest.parent cuts).cost +
    (partitionSelectedEdges G rooted.forest.parent
      (buildCutChildFlags G rooted.forest.parent cuts).val T.edges.toList).cost ≤ _
  omega

end SSSP.Local
