import SSSP.Primitives.TreeQueries

/-!
# Imported static tree-query algorithms

These are external algorithm interfaces, not assertions about the preprocessing
procedures implemented in `SSSP.Primitives.TreeQueries`.

Sources (author-hosted primary papers):
* M. A. Bender and M. Farach-Colton, *The LCA Problem Revisited* (2000),
  Lemma 3 and Sections 4--4.1:
  https://www3.cs.stonybrook.edu/~bender/newpub/BenderFa00-lca.pdf
* M. A. Bender and M. Farach-Colton, *The Level Ancestor Problem simplified*,
  Theoretical Computer Science 321 (2004), 5--12, Theorem 13:
  https://www3.cs.stonybrook.edu/~bender/newpub/2004-level.pdf
  DOI: 10.1016/j.tcs.2003.05.002.

Both results concern static, finite, rooted trees represented by word-sized node
identifiers and parent/adjacency arrays on a unit-cost word RAM (including bit
operations, shifts, and indexed table access). `Comp` records those word-RAM
operations. The connected-root hypotheses below retain the papers' tree scope;
forest augmentation, query conversion, and applications to graph bottlenecks are
not external assumptions. Depth is the exact number of parent edges, as required
by `RootedForest.depth_parent` and `depth_root`.

The imported theorem supplies an implementation with a private state type and
uniform finite constants. No numerical constants are attributed to the papers.
Queries consume the state returned by that implementation. A state is a valid
preprocessed index; the type need not contain arbitrary uninitialized memory.
-/
set_option autoImplicit false
namespace SSSP.External
open SSSP.Model SSSP.Primitives

/-- Supplied adjacency arrays for the rooted tree; constructing these from a
parent array is an application-side preprocessing step, not an imported claim. -/
structure StaticTreeInput {n : ℕ} (F : RootedForest n) where
  children : Fin n → List (Fin n)
  children_mem : ∀ p v, v ∈ children p ↔ F.parent v = some p
  children_nodup : ∀ p, (children p).Nodup
  children_size : (∑ p : Fin n, (children p).length) ≤ n

structure StaticLCAImplementation where
  State : {n : ℕ} → RootedForest n → Type
  preprocessingConstant : ℕ
  queryConstant : ℕ
  preprocessingConstant_pos : 1 ≤ preprocessingConstant
  queryConstant_pos : 1 ≤ queryConstant
  build : {n : ℕ} → (F : RootedForest n) → StaticTreeInput F → (root : Fin n) →
    F.parent root = none → (∀ v, F.IsAncestor root v) → Comp (State F)
  query : {n : ℕ} → {F : RootedForest n} → State F →
    Fin n → Fin n → Comp (Option (Fin n))
  query_correct : ∀ {n : ℕ} {F : RootedForest n} (index : State F) (u v : Fin n),
    (query index u v).val = F.lca u v
  build_cost : ∀ {n : ℕ} (F : RootedForest n) (input : StaticTreeInput F) (root : Fin n)
    (hroot : F.parent root = none) (hconnected : ∀ v, F.IsAncestor root v),
    (build F input root hroot hconnected).cost ≤ preprocessingConstant * n
  query_cost : ∀ {n : ℕ} {F : RootedForest n} (index : State F) (u v : Fin n),
    (query index u v).cost ≤ queryConstant

/-- Bender--Farach-Colton (2000), Lemma 3 + Sections 4--4.1: there exists
one uniform static rooted-tree LCA algorithm with linear preprocessing and
constant query time in the word-RAM model. -/
axiom benderFarachColtonLCA : Nonempty StaticLCAImplementation

structure StaticLAImplementation where
  State : {n : ℕ} → RootedForest n → Type
  preprocessingConstant : ℕ
  queryConstant : ℕ
  preprocessingConstant_pos : 1 ≤ preprocessingConstant
  queryConstant_pos : 1 ≤ queryConstant
  build : {n : ℕ} → (F : RootedForest n) → StaticTreeInput F → (root : Fin n) →
    F.parent root = none → (∀ v, F.IsAncestor root v) → Comp (State F)
  query : {n : ℕ} → {F : RootedForest n} → State F →
    (v : Fin n) → (d : ℕ) → d ≤ F.depth v → Comp (Fin n)
  query_correct : ∀ {n : ℕ} {F : RootedForest n} (index : State F)
    (v : Fin n) (d : ℕ) (hd : d ≤ F.depth v),
    (query index v d hd).val = F.ancestorAt v d
  build_cost : ∀ {n : ℕ} (F : RootedForest n) (input : StaticTreeInput F) (root : Fin n)
    (hroot : F.parent root = none) (hconnected : ∀ v, F.IsAncestor root v),
    (build F input root hroot hconnected).cost ≤ preprocessingConstant * n
  query_cost : ∀ {n : ℕ} {F : RootedForest n} (index : State F)
    (v : Fin n) (d : ℕ) (hd : d ≤ F.depth v),
    (query index v d hd).cost ≤ queryConstant

/-- Bender--Farach-Colton (2004), Theorem 13: there exists one uniform
static rooted-tree level-ancestor algorithm with linear preprocessing and
constant valid-query time. Theorem 8 is deliberately not used: its preprocessing
bound is O(n log n). -/
axiom benderFarachColtonLevelAncestor : Nonempty StaticLAImplementation

noncomputable def staticLCA : StaticLCAImplementation :=
  Classical.choice benderFarachColtonLCA

noncomputable def staticLA : StaticLAImplementation :=
  Classical.choice benderFarachColtonLevelAncestor

end SSSP.External
