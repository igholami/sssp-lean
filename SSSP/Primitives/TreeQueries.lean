import SSSP.Primitives.TreeQueriesCore
import SSSP.Primitives.StoredLCAConstruction
import SSSP.Primitives.StoredLAConstruction

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-! ## Section 6: Combined Tree Queries (Lemma 3.9 / `lem:trees`) -/


/-- Overhead for the concrete Euler-tour and marked-tree query implementations.
The public interface no longer obtains its implementation from external axioms.
The preprocessing operation model is still the project's recorded trace model;
realization of its stored tables is a separate obligation. -/
def treeQueryOverhead : ℕ := 30

theorem treeQueryOverhead_pos : 1 ≤ treeQueryOverhead := by
  norm_num [treeQueryOverhead]

/-- Retain the concrete Euler-tour LCA and marked-tree level-ancestor tables
whose lookup algorithms and mathematical specifications are proved above. -/
structure TreeQueryIndex {k : ℕ} (F : RootedForest k) where
  lcaIndex : LCAIndex F
  laIndex : LAIndex F

/-- Checked preprocessing retaining the arrays returned by both concrete
construction pipelines. Unqueried marked-tree rows remain ghost entries. -/
noncomputable opaque certifiedTreeQueryBuild {k : ℕ} (F : RootedForest k) :
    {run : Comp (TreeQueryIndex F) // run.cost ≤ 1100 * treeQueryOverhead * (k+1)} := by
  let run : Comp (TreeQueryIndex F) :=
    Comp.bind (buildStoredLCA F) fun lcaIndex =>
      Comp.bind (buildStoredLA F) fun laIndex => Comp.pure ⟨lcaIndex,laIndex⟩
  refine ⟨run,?_⟩
  have hl := buildStoredLCA_cost_le F
  have ha := buildStoredLA_cost_le F
  simp only [run,Comp.bind_cost',Comp.pure_cost,add_zero,treeQueryOverhead,Nat.mul_one]
  omega

noncomputable def buildTreeQueries {k : ℕ} (F : RootedForest k) : Comp (TreeQueryIndex F) :=
  (certifiedTreeQueryBuild F).val

theorem buildTreeQueries_cost_le {k : ℕ} (F : RootedForest k) :
    (buildTreeQueries F).cost ≤ 1100 * treeQueryOverhead * (k+1) :=
  (certifiedTreeQueryBuild F).property

/-- The public query executes the retained Euler-tour table lookup. -/
noncomputable opaque TreeQueryIndex.certifiedLCA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) :
    {run : Comp (Option (Fin k)) // run.val = F.lca u v ∧
      run.cost ≤ 20 * treeQueryOverhead} := by
  exact ⟨SSSP.Primitives.queryLCA idx.lcaIndex u v,
    SSSP.Primitives.queryLCA_val idx.lcaIndex u v,
    by have h := SSSP.Primitives.queryLCA_cost_le idx.lcaIndex u v
       simp only [treeQueryOverhead]
       omega⟩

/-- The public query executes the retained marked-tree table lookup. -/
noncomputable opaque TreeQueryIndex.certifiedLA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    {run : Comp (Fin k) // run.val = F.ancestorAt v j ∧
      run.cost ≤ 15 * treeQueryOverhead} := by
  exact ⟨SSSP.Primitives.queryLA idx.laIndex v j hj,
    SSSP.Primitives.queryLA_val idx.laIndex v j hj,
    by have h := SSSP.Primitives.queryLA_cost_le idx.laIndex v j hj
       simp only [treeQueryOverhead]
       omega⟩

noncomputable def TreeQueryIndex.queryLCA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) : Comp (Option (Fin k)) :=
  (idx.certifiedLCA u v).val

noncomputable def TreeQueryIndex.queryLA {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) : Comp (Fin k) :=
  (idx.certifiedLA v j hj).val

theorem TreeQueryIndex.queryLCA_val {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) :
    (idx.queryLCA u v).val = F.lca u v :=
  (idx.certifiedLCA u v).property.1

theorem TreeQueryIndex.queryLCA_cost_le {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (u v : Fin k) :
    (idx.queryLCA u v).cost ≤ 20 * treeQueryOverhead :=
  (idx.certifiedLCA u v).property.2

theorem TreeQueryIndex.queryLA_val {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (idx.queryLA v j hj).val = F.ancestorAt v j :=
  (idx.certifiedLA v j hj).property.1

theorem TreeQueryIndex.queryLA_cost_le {k : ℕ} {F : RootedForest k}
    (idx : TreeQueryIndex F) (v : Fin k) (j : ℕ) (hj : j ≤ F.depth v) :
    (idx.queryLA v j hj).cost ≤ 15 * treeQueryOverhead :=
  (idx.certifiedLA v j hj).property.2

attribute [irreducible] treeQueryOverhead buildTreeQueries

end SSSP.Primitives
