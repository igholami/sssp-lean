import SSSP.Local.PartitionHierarchy

/-! Preserve implementation-returned atom graphs and atom caches in hierarchy
data. Equality is used only to transport erased correctness certificates. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

noncomputable def ReplaceableAtom.withStoredGraph {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (graph : PosGraph) (hgraph : graph = atom.graph) :
    ReplaceableAtom phys c where
  c_pos := atom.c_pos
  graph := graph
  proj := fun v => atom.proj (Fin.cast (congrArg (fun H : PosGraph => H.n) hgraph) v)
  edge_feasible := by cases hgraph;exact atom.edge_feasible
  spanTree := Eq.mpr (congrArg (fun G : PosGraph => SpanningTree G.toMultigraph) hgraph) atom.spanTree
  spanTree_lt_two_c := by cases hgraph;exact atom.spanTree_lt_two_c

@[simp] theorem ReplaceableAtom.withStoredGraph_eq {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (graph : PosGraph) (hgraph : graph = atom.graph) :
    atom.withStoredGraph graph hgraph = atom := by
  cases hgraph
  rfl

noncomputable def PartitionHierarchy.withStoredAtoms {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (atoms : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → ReplaceableAtom phys (PH.atomCutoff p hp))
    (hatoms : atoms = PH.atom) : PartitionHierarchy D :=
  { PH with
    atom := atoms
    atomEquiv := Eq.mpr
      (congrArg (fun cache => (p : Fin PH.numParts) → (hp : PH.isAtom p = true) →
        {x : Fin D.N // PH.partOf x = p} ≃ Fin (cache p hp).graph.n) hatoms) PH.atomEquiv
    atom_proj_eq := by cases hatoms;exact PH.atom_proj_eq
    atom_internal_arc_ge := by cases hatoms;exact PH.atom_internal_arc_ge
    atom_edges_sum_le := by cases hatoms;exact PH.atom_edges_sum_le }

@[simp] theorem PartitionHierarchy.withStoredAtoms_eq {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (atoms : (p : Fin PH.numParts) → (hp : PH.isAtom p = true) → ReplaceableAtom phys (PH.atomCutoff p hp))
    (hatoms : atoms = PH.atom) : PH.withStoredAtoms atoms hatoms = PH := by
  subst atoms
  rfl

end SSSP.Local
