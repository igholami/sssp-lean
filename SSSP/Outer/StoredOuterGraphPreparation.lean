import SSSP.Outer.StoredOuterEdgeTables
import SSSP.Outer.StoredOuterRadialBounds
import SSSP.Outer.StoredOuterRadialGraph
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (tables : AuxEdgeTables D cert)

/-- Retained physical edge/name tables, computed ordinary and special state
IDs, and the actual augmented graph with actual native-entry cache. -/
structure StoredOuterGraphPreparation where
  coordinate : Fin G.n→ℝ
  coordinate_eq : ∀v,coordinate v=J D cert v
  edges : StoredOuterEdgeTables D cert hmst tables
  ownerTree : StoredOwnerTreeData D
  ordinary : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst)
  special : StoredAugmentedStatePacking D cert hmst ordinary.packing
  edgeIndex : StoredPrunedEdgeIndex D cert
  radial : StoredOuterRadialGraph special

noncomputable def buildStoredOuterGraphPreparation (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    Comp (StoredOuterGraphPreparation D cert hmst tables) :=
  let retained:=buildStoredOuterPrunedEdges D cert tables coordinate hc
  let edges:=buildStoredOuterEdgeTables D cert hmst tables retained
  let ordinary:=prepareStoredOuterOrdinaryGraph (hmst:=hmst) edges.val.incidences coordinate hc
  let special:=buildStoredAugmentedStatePacking D cert hmst tables ordinary.val.packing
  let edgeIndex:=buildStoredPrunedEdgeIndex D cert edges.val.incidences
  let radial:=computeStoredOuterRadialGraph ordinary.val special.val edges.val.incidences tree edgeIndex.val
  {
    val := {
      coordinate:=coordinate
      coordinate_eq:=hc
      edges:=edges.val
      ownerTree:=tree
      ordinary:=ordinary.val
      special:=special.val
      edgeIndex:=edgeIndex.val
      radial:=radial.val }
    trace:=edges.trace++ordinary.trace++special.trace++edgeIndex.trace++radial.trace }

/-- The upstream owner scheduler runs once and its returned coordinates feed
all physical pruning, scalar/shell preparation and augmented graph construction. -/
noncomputable def computeStoredOuterGraphPreparation (tree : StoredOwnerTreeData D)
    (coordinates : Comp {coordinate : Fin G.n→ℝ //∀v,coordinate v=J D cert v}) :
    Comp (StoredOuterGraphPreparation D cert hmst tables) :=
  Comp.bind coordinates fun coordinate=>buildStoredOuterGraphPreparation D cert hmst tables tree coordinate.val coordinate.property

 theorem computeStoredOuterGraphPreparation_cost (tree : StoredOwnerTreeData D)
    (coordinates : Comp {coordinate : Fin G.n→ℝ //∀v,coordinate v=J D cert v}) :
    (computeStoredOuterGraphPreparation D cert hmst tables tree coordinates).cost=coordinates.cost+
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinates.val.val coordinates.val.property).cost :=
  Comp.bind_cost' _ _

 theorem buildStoredOuterGraphPreparation_cost (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    let retained:=buildStoredOuterPrunedEdges D cert tables coordinate hc
    let edges:=buildStoredOuterEdgeTables D cert hmst tables retained
    let ordinary:=prepareStoredOuterOrdinaryGraph (hmst:=hmst) edges.val.incidences coordinate hc
    (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).cost≤
      ordinary.cost+cert.dict.length+289*G.m+344*G.n := by
  let retained:=buildStoredOuterPrunedEdges D cert tables coordinate hc
  let edges:=buildStoredOuterEdgeTables D cert hmst tables retained
  let ordinary:=prepareStoredOuterOrdinaryGraph (hmst:=hmst) edges.val.incidences coordinate hc
  let special:=buildStoredAugmentedStatePacking D cert hmst tables ordinary.val.packing
  let edgeIndex:=buildStoredPrunedEdgeIndex D cert edges.val.incidences
  let radial:=computeStoredOuterRadialGraph ordinary.val special.val edges.val.incidences tree edgeIndex.val
  have hr : retained.cost≤30*G.m:=buildStoredOuterPrunedEdges_cost D cert tables coordinate hc
  have he : edges.cost≤retained.cost+G.n+cert.dict.length+19*G.m:=buildStoredOuterEdgeTables_cost D cert hmst tables retained
  have hs : special.cost≤9*G.n:=buildStoredAugmentedStatePacking_cost D cert hmst tables ordinary.val.packing
  have hi : edgeIndex.cost≤8*G.m:=buildStoredPrunedEdgeIndex_cost D cert edges.val.incidences
  have hg : radial.cost≤29*ordinary.val.arcs.length+276*G.n:=
    computeStoredOuterRadialGraph_cost ordinary.val special.val edges.val.incidences tree edgeIndex.val
  have hl : ordinary.val.arcs.length≤8*G.m+2*G.n:=
    prepareStoredOuterOrdinaryGraph_arcs_le (hmst:=hmst) edges.val.incidences coordinate hc
  unfold buildStoredOuterGraphPreparation
  simp only [Comp.cost,List.length_append]
  change edges.cost+ordinary.cost+special.cost+edgeIndex.cost+radial.cost≤
    ordinary.cost+cert.dict.length+289*G.m+344*G.n
  omega
end SSSP.Outer
