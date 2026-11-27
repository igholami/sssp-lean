import SSSP.Local.RuntimeOriginalThresholds
import SSSP.Local.StoredForestHierarchy

/-! Changing only the physical feasibility proof preserves the computed
forest certificate and all numeric graph and hierarchy arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : StateGraph (reducedGraph G T).toMultigraph} {k : ℕ}
  {F : RootedForest k} {height : Fin k→ℝ} {leaf : Fin D.N→Fin k}

theorem ForestHierarchyCertificate.toOriginal
    (certificate : ForestHierarchyCertificate D F height leaf) :
    ForestHierarchyCertificate (reducedStateGraphToOriginal G T D) F height leaf where
  leaf_injective := certificate.leaf_injective
  leaf_is_leaf := certificate.leaf_is_leaf
  terminal_descendant := certificate.terminal_descendant
  nonterminal_degree := certificate.nonterminal_degree
  height_positive := certificate.height_positive
  height_parent := certificate.height_parent
  global_scc := fun s t =>(certificate.global_scc s t).trans
    (reducedStateGraphToOriginal_scc_iff G T D (fun _ =>True) s t).symm
  same_child_scc := by
    intro c C hp s t hs ht
    exact (reducedStateGraphToOriginal_scc_iff G T D _ s t).mpr
      (certificate.same_child_scc c C hp s t hs ht)
  distinct_children_not_scc := by
    intro C c₁ c₂ hp₁ hp₂ hne s t hs ht hSCC
    exact certificate.distinct_children_not_scc C c₁ c₂ hp₁ hp₂ hne s t hs ht
      ((reducedStateGraphToOriginal_scc_iff G T D _ s t).mp hSCC)
  node_component := by
    intro C hn
    obtain ⟨P,hP,hcomp⟩ := certificate.node_component C hn
    refine ⟨P,hP,?_⟩
    intro s hs t
    exact (reducedStateGraphToOriginal_scc_iff G T D P s t).trans (hcomp s hs t)
theorem ForestHierarchyCertificate.congrLeaf
    {phys : Multigraph} {D : StateGraph phys} {k : ℕ} {F : RootedForest k}
    {height : Fin k→ℝ} {leaf other : Fin D.N→Fin k}
    (certificate : ForestHierarchyCertificate D F height leaf) (he : leaf=other) :
    ForestHierarchyCertificate D F height other := he ▸ certificate
end SSSP.Local
