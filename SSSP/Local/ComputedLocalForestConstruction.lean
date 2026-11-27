import SSSP.Local.StoredLocalRadialConstruction
import SSSP.Local.RuntimePrunedLocalForest

/-! Compose the retained owner construction with the full local forest pipeline.
There are no externally supplied coordinate, macro, shell, pivot or cut arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem constructedOwner_cuts (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1≤b) (e : Fin G.m) :
    e∈(buildOwnerConstructionData G T b hb).val.assignment.cutList ↔
      e∈(buildOwnerConstructionData G T b hb).val.decomp.cutEdges := Iff.rfl

structure ComputedLocalForestResult (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)
  forest : RuntimePrunedLocalForest G T owners.decomp owners.pivotVertices
    owners.pivotVertices_nodup owners.pivotVertices_mem

noncomputable def buildComputedLocalForestFromReduced (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (reduced : PosGraph) (hreduced : reduced = reducedGraph G T) :
    Comp (ComputedLocalForestResult G T) := by
  have hb : 1≤localB G.n := one_le_pow₀ (L_ge_one G.n)
  let reducedTree : SpanningTree reduced.toMultigraph :=
    hreduced.symm ▸ reducedSpanningTree G T
  let actualOwners := buildOwnerConstructionData reduced reducedTree (localB G.n) hb
  let owners : Comp (OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) := by
    subst reduced
    exact actualOwners
  let index := buildOwnerStoredBottleneck owners.val
    (fun v => congrFun owners.val.owner_eq v) (by
      subst reduced
      simpa only [owners, actualOwners, reducedTree] using
        constructedOwner_pivots (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb) G.n
  let input := Comp.bind index (buildStoredLocalRadialInput owners.val)
  let forest := computeRuntimePrunedLocalForest G T owners.val.decomp owners.val.pivotVertices
    owners.val.pivotVertices_nodup owners.val.pivotVertices_mem hmst input owners.val.assignment.cutList
    (by
      subst reduced
      simpa only [owners, actualOwners, reducedTree] using
        constructedOwner_cuts (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) hb)
  exact {val:=⟨owners.val,forest.val⟩,trace:=owners.trace++forest.trace}

noncomputable def buildComputedLocalForest (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) : Comp (ComputedLocalForestResult G T) :=
  buildComputedLocalForestFromReduced G T hmst (reducedGraph G T) rfl

end SSSP.Local
