import SSSP.Primitives.TightArcConstruction

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def storedTightGraph (G : Multigraph) (labels : Fin G.n → ℝ) : Digraph :=
  (buildDirectedGraph Prod.fst (fun a => a.2.1)
    (scanTightEdges G labels (List.finRange G.m)).val).val

theorem storedTightGraph_adj (G : Multigraph) (labels : Fin G.n → ℝ)
    (x y : Fin G.n) :
    y ∈ (storedTightGraph G labels).adj x ↔
      ∃ e, G.EdgeStep x y e ∧ labels x + G.w e = labels y := by
  change y ∈ (buildDirectedAdjacency Prod.fst (fun a => a.2.1)
    (scanTightEdges G labels (List.finRange G.m)).val).val x ↔ _
  rw [buildDirectedAdjacency_mem]
  constructor
  · rintro ⟨⟨u,v,e⟩,hm,hu,hv⟩
    dsimp only at hu hv
    subst u v
    have hh := (scanTightEdges_mem G labels _ x y e).mp hm
    exact ⟨e,hh.2⟩
  · rintro ⟨e,he,ht⟩
    exact ⟨(x,y,e),(scanTightEdges_mem G labels _ x y e).mpr
      ⟨List.mem_finRange e,he,ht⟩,rfl,rfl⟩

/-- Both BFS and edge recovery consume the actual tight-arc list. No
per-child adjacency search is performed to recover an edge identifier. -/
noncomputable def buildTightParents (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    Comp (SearchResult G.n × (Fin G.n → Option (Fin G.n × Fin G.m))) :=
  let arcs := scanTightEdges G labels (List.finRange G.m)
  let graph := buildDirectedGraph Prod.fst (fun a => a.2.1) arcs.val
  let search := bfs graph.val s
  let parent := recoverParentArcs search.val.parent arcs.val
  {val := (search.val,parent.val),
   trace := arcs.trace ++ graph.trace ++ search.trace ++ parent.trace}

theorem buildTightParents_cost (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    (buildTightParents G s labels).cost ≤ 51*G.m+10*G.n+2 := by
  let arcs := (scanTightEdges G labels (List.finRange G.m)).val
  let graph := buildDirectedGraph Prod.fst (fun a => a.2.1) arcs
  have hs := scanTightEdges_cost G labels (List.finRange G.m)
  have hl := scanTightEdges_length G labels (List.finRange G.m)
  simp only [List.length_finRange] at hs hl
  change arcs.length ≤ 2*G.m at hl
  have hg := buildDirectedGraph_cost Prod.fst (fun a => a.2.1) arcs
  have hb := bfs_cost_le graph.val s
  change (bfs graph.val s).cost ≤ 8*G.n+5*arcs.length+2 at hb
  have hr := recoverParentArcs_cost (bfs graph.val s).val.parent arcs
  change (recoverParentArcs (bfs graph.val s).val.parent arcs).cost ≤ G.n+7*arcs.length at hr
  change ((scanTightEdges G labels (List.finRange G.m)).trace ++ graph.trace ++
    (bfs graph.val s).trace ++ (recoverParentArcs (bfs graph.val s).val.parent arcs).trace).length ≤ _
  simp only [List.length_append]
  change graph.cost = G.n+4*arcs.length at hg
  change (scanTightEdges G labels (List.finRange G.m)).cost+graph.cost+
    (bfs graph.val s).cost+(recoverParentArcs (bfs graph.val s).val.parent arcs).cost ≤ _
  omega

theorem buildTightParents_correct (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    let out := (buildTightParents G s labels).val
    (∀ v, (out.2 v).map Prod.fst = out.1.parent v) ∧
    out.2 s = none ∧
    (∀ v p e, out.2 v = some (p,e) →
      G.EdgeStep p v e ∧ labels p + G.w e = labels v) ∧
    (∃ rank : Fin G.n → ℕ, ∀ v p e,
      out.2 v = some (p,e) → rank p < rank v) := by
  let arcs := (scanTightEdges G labels (List.finRange G.m)).val
  let graph := (buildDirectedGraph Prod.fst (fun a => a.2.1) arcs).val
  let search : SearchResult G.n := (bfs graph s).val
  let recovered : Fin G.n → Option (Fin G.n × Fin G.m) := (recoverParentArcs search.parent arcs).val
  have hb := bfs_correct graph s
  obtain ⟨rank,hrank⟩ := hb.2.2.2.2.2
  have hproject : ∀ v : Fin G.n, (recovered v).map Prod.fst = search.parent v := by
    intro v
    cases hp : search.parent v with
    | none =>
      have hn := recoverParentArcs_none search.parent arcs v hp
      rw [show recovered v = none from hn]
      rfl
    | some p =>
      have ha := (hrank v p hp).1
      change v ∈ (buildDirectedAdjacency Prod.fst (fun a => a.2.1) arcs).val p at ha
      rw [buildDirectedAdjacency_mem] at ha
      obtain ⟨⟨u,w,e⟩,hm,hu,hw⟩ := ha
      dsimp only at hu hw
      subst u w
      obtain ⟨f,hf⟩ := recoverParentArcs_hit search.parent arcs v p hp ⟨e,hm⟩
      rw [show recovered v = some (p,f) from hf]
      rfl
  change (∀ v, (recovered v).map Prod.fst = search.parent v) ∧ recovered s = none ∧ _
  refine ⟨hproject,recoverParentArcs_none search.parent arcs s hb.2.2.2.1,?_,?_⟩
  · intro v p e hp
    have hm := (recoverParentArcs_some search.parent arcs v p e hp).1
    exact ((scanTightEdges_mem G labels _ p v e).mp hm).2
  · refine ⟨rank,?_⟩
    intro v p e hp
    have hm := (recoverParentArcs_some search.parent arcs v p e hp).2
    exact (hrank v p hm).2

end SSSP.Primitives
