import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.MST

namespace SSSP.Primitives
open SSSP.Model

/-- Materialize canonical adjacency lists from the edge array. The returned graph
uses the lists actually computed by the incidence traversal. -/
noncomputable def prepareAdjacency (G : Multigraph)
    (hcanonical : ∀ z, G.adj z = (List.finRange G.m).filter
      (fun e => decide (G.u e = z ∨ G.v e = z))) : Comp { graph : Multigraph // graph = G } := by
  let c := buildIncidences G.u G.v (List.finRange G.m)
  have hAdj : c.val = G.adj := by
    funext z
    exact (buildIncidences_val G.u G.v (List.finRange G.m) z).trans (hcanonical z).symm
  let actualGraph : Multigraph :=
    { G with
      adj := c.val
      adj_mem := by simpa only [hAdj] using G.adj_mem
      adj_nodup := by simpa only [hAdj] using G.adj_nodup
      adj_sum_len := by simpa only [hAdj] using G.adj_sum_len }
  have hG : actualGraph = G := by
    dsimp only [actualGraph]
    cases G with
    | mk n m src dst w hw adj ham han has =>
      dsimp only [c] at hAdj ⊢
      subst adj
      rfl
  exact ⟨⟨actualGraph, hG⟩, c.trace⟩

@[simp] theorem prepareAdjacency_val (G : Multigraph) (hcanonical) :
    (prepareAdjacency G hcanonical).val = ⟨G, rfl⟩ :=
  Subtype.ext (prepareAdjacency G hcanonical).val.property

@[simp] theorem prepareAdjacency_cost (G : Multigraph) (hcanonical) :
    (prepareAdjacency G hcanonical).cost =
      (buildIncidences G.u G.v (List.finRange G.m)).cost := rfl

noncomputable def buildMSTWithAdjacency (G : Multigraph)
    (hcanonical : ∀ z, G.adj z = (List.finRange G.m).filter
      (fun e => decide (G.u e = z ∨ G.v e = z)))
    (hconn : ∀ x y, G.Reachable x y) (hn : 1 ≤ G.n) : Comp (SpanningTree G) :=
  Comp.bind (prepareAdjacency G hcanonical) fun g =>
    let mst := buildMST g.val (g.property.symm ▸ hconn)
      (g.property.symm ▸ hn)
    { val := g.property ▸ mst.val, trace := mst.trace }

@[simp] theorem buildMSTWithAdjacency_val (G : Multigraph)
    (hcanonical : ∀ z, G.adj z = (List.finRange G.m).filter
      (fun e => decide (G.u e = z ∨ G.v e = z)))
    (hconn : ∀ x y, G.Reachable x y) (hn : 1 ≤ G.n) :
    (buildMSTWithAdjacency G hcanonical hconn hn).val = (buildMST G hconn hn).val := by
  simp only [buildMSTWithAdjacency, Comp.bind_val']
  generalize hg : (prepareAdjacency G hcanonical).val = g
  rcases g with ⟨graph, heq⟩
  cases heq
  rfl

@[simp] theorem buildMSTWithAdjacency_cost (G : Multigraph)
    (hcanonical : ∀ z, G.adj z = (List.finRange G.m).filter
      (fun e => decide (G.u e = z ∨ G.v e = z)))
    (hconn : ∀ x y, G.Reachable x y) (hn : 1 ≤ G.n) :
    (buildMSTWithAdjacency G hcanonical hconn hn).cost =
      (buildIncidences G.u G.v (List.finRange G.m)).cost + (buildMST G hconn hn).cost := by
  simp only [buildMSTWithAdjacency, Comp.bind_cost', prepareAdjacency_cost]
  generalize hg : (prepareAdjacency G hcanonical).val = g
  rcases g with ⟨graph, heq⟩
  cases heq
  rfl

end SSSP.Primitives
