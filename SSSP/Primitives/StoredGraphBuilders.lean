import SSSP.Primitives.GraphComponentLabels
import SSSP.Primitives.EdgeSearchNetwork
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

def storedEdgeIndices {G H : Multigraph} (h : H=G) (edges : List (Fin G.m)) : List (Fin H.m) :=
  h.symm ▸ edges

def transportGraphComponents {G H : Multigraph} (h : H=G) (edges : List (Fin G.m))
    (data : GraphComponentData H (storedEdgeIndices h edges)) : GraphComponentData G edges := by
  subst H
  exact data

/-- Execute all endpoint reads and component construction on retained graph fields;
only the returned certified data is transported to the canonical specification. -/
def buildStoredGraphComponents (G H : Multigraph) (h : H=G) (edges : List (Fin G.m)) :
    Comp (GraphComponentData G edges) :=
  let run := buildGraphComponentData H (storedEdgeIndices h edges)
  {val := transportGraphComponents h edges run.val,trace := run.trace}

theorem buildStoredGraphComponents_cost (G H : Multigraph) (h : H=G)
    (hn : 1≤G.n) (edges : List (Fin G.m)) :
    ((buildStoredGraphComponents G H h edges).cost : ℝ) ≤
      120*((edges.length:ℝ)+(G.n:ℝ)*tau G.n) := by
  subst H
  exact buildGraphComponentData_cost G hn edges

def transportEdgeNetwork {G H : Multigraph} (h : H=G) (edges : List (Fin G.m))
    (data : EdgeSearchNetwork H (storedEdgeIndices h edges)) : EdgeSearchNetwork G edges := by
  subst H
  exact data

noncomputable def buildStoredEdgeNetwork (G H : Multigraph) (h : H=G) (edges : List (Fin G.m)) :
    Comp (EdgeSearchNetwork G edges) :=
  let run := buildEdgeSearchNetwork H (storedEdgeIndices h edges)
  {val := transportEdgeNetwork h edges run.val,trace := run.trace}

theorem buildStoredEdgeNetwork_cost (G H : Multigraph) (h : H=G)
    (edges : List (Fin G.m)) :
    (buildStoredEdgeNetwork G H h edges).cost ≤ 4*G.n+17*edges.length := by
  subst H
  exact buildEdgeSearchNetwork_cost G edges
theorem buildStoredGraphComponents_eq (G H : Multigraph) (h : H=G) (edges : List (Fin G.m)) :
    buildStoredGraphComponents G H h edges=buildGraphComponentData G edges := by
  subst H
  rfl

theorem buildStoredEdgeNetwork_eq (G H : Multigraph) (h : H=G) (edges : List (Fin G.m)) :
    buildStoredEdgeNetwork G H h edges=buildEdgeSearchNetwork G edges := by
  subst H
  rfl
end SSSP.Primitives
