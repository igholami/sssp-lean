import SSSP.Local.StoredPhysicalEdgeRows
import SSSP.Local.StoredReductionQueries

/-! Materialize the reduced graph from computed kept IDs and copied fields.
Its positive/connected certificates refer only to the returned graph arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (T : SpanningTree G.toMultigraph)

structure StoredReducedGraph where
  kept : List (Fin G.m)
  kept_eq : kept=reducedEdgeList G T
  rows : StoredPhysicalEdgeRows G.toMultigraph kept
  graph : PosGraph
  graph_eq : graph.toMultigraph=(buildStoredRuntimeBlockGraph rows.records).val
  ordered_adjacency : ∀x,graph.adj x=(List.finRange graph.m).filter
    (fun e => decide (graph.u e=x ∨ graph.v e=x))
  n_eq : graph.n=G.n
  m_eq : graph.m=rows.records.size
  origin : Fin graph.m → Fin G.m
  origin_eq : ∀e,origin e=rows.origin (Fin.cast m_eq e)
  source_eq : ∀e,Fin.cast n_eq (graph.u e)=G.u (origin e)
  target_eq : ∀e,Fin.cast n_eq (graph.v e)=G.v (origin e)
  weight_eq : ∀e,graph.w e=G.w (origin e)

noncomputable def buildStoredReducedGraphFromKept (kept : {es : List (Fin G.m) //es=reducedEdgeList G T}) :
    Comp (StoredReducedGraph T) := by
  let rows := buildStoredPhysicalEdgeRows G.toMultigraph kept.val
  let raw := buildStoredRuntimeBlockGraph rows.val.records
  have hconnected : ∀x y : Fin G.n,raw.val.Reachable x y := by
    have lift : ∀{x y : Fin G.n} (p : G.toMultigraph.Walk x y),
        WalkUsesOnly T.edges p → raw.val.Reachable x y := by
      intro x y p
      induction p with
      | nil x => intro _;exact raw.val.reachable_refl x
      | @cons x y z e hstep rest ih =>
        intro hp
        obtain ⟨q⟩ := ih hp.2
        have he : e∈kept.val := kept.property.symm ▸ tree_edge_mem_reducedEdgeList G T hp.1
        obtain ⟨j,hj⟩ := rows.val.exists_origin he
        have hs : raw.val.EdgeStep x y j := by
          change (rows.val.records[j.val].source=x ∧ rows.val.records[j.val].target=y) ∨
            (rows.val.records[j.val].source=y ∧ rows.val.records[j.val].target=x)
          rw [rows.val.record_origin j,hj]
          exact hstep
        exact ⟨.cons j hs q⟩
    intro x y
    exact lift (treePath T x y) (treePath_usesOnly T x y)
  let graph : PosGraph :=
    { toMultigraph := raw.val
      n_pos := G.n_pos
      w_pos := by
        intro e
        change 0<rows.val.records[e.val].weight
        rw [rows.val.record_origin e]
        exact G.w_pos _
      connected := hconnected }
  exact
    { val :=
        { kept := kept.val
          kept_eq := kept.property
          rows := rows.val
          graph := graph
          graph_eq := rfl
          ordered_adjacency := by
            intro x
            exact buildIncidences_val _ _ _ x
          n_eq := rfl
          m_eq := rfl
          origin := rows.val.origin
          origin_eq := fun _ => rfl
          source_eq := by
            intro e
            change rows.val.records[e.val].source=G.u (rows.val.origin e)
            rw [rows.val.record_origin e]
            rfl
          target_eq := by
            intro e
            change rows.val.records[e.val].target=G.v (rows.val.origin e)
            rw [rows.val.record_origin e]
            rfl
          weight_eq := by
            intro e
            change rows.val.records[e.val].weight=G.w (rows.val.origin e)
            rw [rows.val.record_origin e]
            rfl }
      trace := rows.trace++raw.trace }

theorem buildStoredReducedGraphFromKept_cost (kept : {es : List (Fin G.m) //es=reducedEdgeList G T}) :
    (buildStoredReducedGraphFromKept T kept).cost≤G.n+19*kept.val.length := by
  let rows := buildStoredPhysicalEdgeRows G.toMultigraph kept.val
  have hr := buildStoredPhysicalEdgeRows_cost G.toMultigraph kept.val
  have hg := buildStoredRuntimeBlockGraph_cost rows.val.records
  rw [rows.val.records_size] at hg
  unfold buildStoredReducedGraphFromKept
  simp only [Comp.cost,List.length_append]
  change rows.cost+(buildStoredRuntimeBlockGraph rows.val.records).cost≤_
  change rows.cost=12*kept.val.length at hr
  omega

noncomputable def buildStoredReducedGraph (root : Fin G.n) (edges : List (Fin G.m))
    (hnd : edges.Nodup) (he : edges.toFinset=T.edges) : Comp (StoredReducedGraph T) :=
  Comp.bind (buildComputedReducedEdges T root edges hnd he) (buildStoredReducedGraphFromKept T)

theorem buildStoredReducedGraph_cost (root : Fin G.n) (edges : List (Fin G.m))
    (hnd : edges.Nodup) (he : edges.toFinset=T.edges) :
    (buildStoredReducedGraph T root edges hnd he).cost≤
      (1100*treeQueryOverhead+121)*(G.n+1)+(20*treeQueryOverhead+35)*G.m := by
  let kept := buildComputedReducedEdges T root edges hnd he
  have hk := buildComputedReducedEdges_cost T root edges hnd he
  have hg := buildStoredReducedGraphFromKept_cost T kept.val
  have hl : kept.val.val.length≤G.m := by
    rw [kept.val.property]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  unfold buildStoredReducedGraph
  rw [Comp.bind_cost']
  change kept.cost+(buildStoredReducedGraphFromKept T kept.val).cost≤_
  change kept.cost≤(1100*treeQueryOverhead+120)*(G.n+1)+(20*treeQueryOverhead+16)*G.m at hk
  nlinarith

end SSSP.Local
