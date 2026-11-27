import SSSP.Local.StoredAtoms

/-! Retain both an implementation-returned positive graph and its actual MST
in an atom. Generic transport proofs keep concrete atom constructions opaque. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

noncomputable def ReplaceableAtom.withStoredGraphAndTree {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c) (graph : PosGraph) (hgraph : graph=atom.graph)
    (tree : SpanningTree graph.toMultigraph)
    (short : ∀e∈tree.edges,graph.w e<2*c) : ReplaceableAtom phys c :=
  {atom.withStoredGraph graph hgraph with spanTree:=tree,spanTree_lt_two_c:=short}

theorem ReplaceableAtom.storedMST_short {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c)
    (hmst : atom.spanTree=(buildMST atom.graph.toMultigraph atom.graph.connected atom.graph.n_pos).val)
    (graph : PosGraph) (hgraph : graph=atom.graph) :
    ∀e∈(buildMST graph.toMultigraph graph.connected graph.n_pos).val.edges,graph.w e<2*c := by
  cases hgraph
  rw [←hmst]
  exact atom.spanTree_lt_two_c

noncomputable def ReplaceableAtom.withStoredMST {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c)
    (hmst : atom.spanTree=(buildMST atom.graph.toMultigraph atom.graph.connected atom.graph.n_pos).val)
    (prepared : {graph : PosGraph //graph=atom.graph})
    (tree : SpanningTree prepared.val.toMultigraph)
    (htree : tree=(buildMST prepared.val.toMultigraph prepared.val.connected prepared.val.n_pos).val) :
    ReplaceableAtom phys c :=
  atom.withStoredGraphAndTree prepared.val prepared.property tree (by
    rw [htree]
    exact atom.storedMST_short hmst prepared.val prepared.property)

@[simp] theorem ReplaceableAtom.withStoredMST_eq {phys : Multigraph} {c : ℝ}
    (atom : ReplaceableAtom phys c)
    (hmst : atom.spanTree=(buildMST atom.graph.toMultigraph atom.graph.connected atom.graph.n_pos).val)
    (prepared : {graph : PosGraph //graph=atom.graph})
    (tree : SpanningTree prepared.val.toMultigraph)
    (htree : tree=(buildMST prepared.val.toMultigraph prepared.val.connected prepared.val.n_pos).val) :
    atom.withStoredMST hmst prepared tree htree=atom := by
  rcases prepared with ⟨graph,hgraph⟩
  cases hgraph
  subst tree
  cases atom with
  | mk cpos graph proj feasible spanTree short =>
    dsimp only at hmst
    unfold ReplaceableAtom.withStoredMST ReplaceableAtom.withStoredGraphAndTree
    simp only [ReplaceableAtom.withStoredGraph]
    congr 1
    exact hmst.symm

end SSSP.Local
