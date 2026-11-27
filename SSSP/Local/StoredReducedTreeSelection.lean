import SSSP.Local.StoredReductionView

/-! Recover the reduced MST IDs by reading the materialized origin array and
the original MST's retained membership flags. No tree edge set is enumerated. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}

noncomputable def StoredReducedGraph.tree (data : StoredReducedGraph T) : SpanningTree data.graph.toMultigraph :=
  data.canonical_graph.symm ▸reducedSpanningTree G T

private theorem transportedTree_mem {A B : PosGraph} (h : A=B)
    (tree : SpanningTree B.toMultigraph) (e : Fin A.m) :
    e∈(h.symm ▸tree).edges ↔Fin.cast (congrArg (fun H : PosGraph =>H.m) h) e∈tree.edges :=by
  cases h
  rfl

theorem StoredReducedGraph.tree_mem (data : StoredReducedGraph T) (e : Fin data.graph.m) :
    e∈data.tree.edges ↔data.origin e∈T.edges :=by
  rw [StoredReducedGraph.tree,transportedTree_mem data.canonical_graph]
  have he : Fin.cast (congrArg (fun H : PosGraph =>H.m) data.canonical_graph) e=data.edgeIndex e :=by
    apply Fin.ext
    rfl
  rw [he,data.origin_canonical]
  simp only [reducedSpanningTree,SpanningTree.ofConnectedCard,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def readStoredReducedTreeEdges (data : StoredReducedGraph T) (flags : Fin G.m→Bool) :
    List (Fin data.graph.m)→Comp (List (Fin data.graph.m))
  | [] =>Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead (data.origin e)) fun origin =>
    Comp.bind (Comp.emit .arrayRead (flags origin)) fun selected =>
    Comp.bind (Comp.emit .branch selected) fun selected =>
    Comp.bind (readStoredReducedTreeEdges data flags rest) fun tail =>
      if selected then Comp.emit .arrayWrite (e::tail) else Comp.pure tail

theorem readStoredReducedTreeEdges_val (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (edges : List (Fin data.graph.m)) :
    (readStoredReducedTreeEdges data flags edges).val=edges.filter (fun e =>flags (data.origin e)) :=by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [readStoredReducedTreeEdges,Comp.bind_val',Comp.emit_val,ih]
    cases hf : flags (data.origin e) <;> simp only [hf,List.filter_cons,Bool.false_eq_true,↓reduceIte,Comp.pure_val,Comp.emit_val]

theorem readStoredReducedTreeEdges_cost (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (edges : List (Fin data.graph.m)) :
    (readStoredReducedTreeEdges data flags edges).cost≤4*edges.length :=by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [readStoredReducedTreeEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    cases hf : flags (data.origin e) <;> simp only [hf,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.emit_cost] <;> omega

structure StoredReducedTreeSelection (data : StoredReducedGraph T) where
  selected : List (Fin data.graph.m)
  nodup : selected.Nodup
  spec : selected.toFinset=data.tree.edges

noncomputable def buildStoredReducedTreeSelection (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (hflags : ∀e,flags e=true ↔e∈T.edges) : Comp (StoredReducedTreeSelection data) :=by
  let selected :=readStoredReducedTreeEdges data flags (List.finRange data.graph.m)
  have he :=readStoredReducedTreeEdges_val data flags (List.finRange data.graph.m)
  have hn : selected.val.Nodup :=by rw [show selected.val=_ from he];exact (List.nodup_finRange _).filter _
  have hs : selected.val.toFinset=data.tree.edges :=by
    ext e
    rw [List.mem_toFinset,he,List.mem_filter]
    simp only [List.mem_finRange,true_and]
    exact (hflags (data.origin e)).trans (data.tree_mem e).symm
  exact ⟨⟨selected.val,hn,hs⟩,selected.trace⟩

theorem buildStoredReducedTreeSelection_cost (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (hflags : ∀e,flags e=true ↔e∈T.edges) :
    (buildStoredReducedTreeSelection data flags hflags).cost≤4*data.graph.m :=by
  have h :=readStoredReducedTreeEdges_cost data flags (List.finRange data.graph.m)
  change (readStoredReducedTreeEdges data flags (List.finRange data.graph.m)).cost≤4*data.graph.m
  simpa only [List.length_finRange] using h
end SSSP.Local
