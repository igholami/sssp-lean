import SSSP.Primitives.TreeForest
import SSSP.Primitives.DependentTableValues

/-! Assemble a forest from actual executed parent/depth row producers. The
reference forest and the row equalities are erased certificates only. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

private theorem forestRows_ext {n : ℕ} (left right : RootedForest n)
    (parent : left.parent=right.parent) (depth : left.depth=right.depth) : left=right := by
  cases left
  cases right
  cases parent
  cases depth
  rfl

noncomputable def buildStoredForestRows {n : ℕ} (F : RootedForest n)
    (rows : Fin n → Comp (Option (Fin n)×ℕ))
    (correct : ∀v,(rows v).val=(F.parent v,F.depth v)) :
    Comp {out : RootedForest n //out=F} := by
  let cache :=buildDependentTable rows
  have parent (v : Fin n) : (cache.val v).1=F.parent v := by
    rw [buildDependentTable_val,correct]
  have depth (v : Fin n) : (cache.val v).2=F.depth v := by
    rw [buildDependentTable_val,correct]
  let stored : RootedForest n := {
    parent :=fun v =>(cache.val v).1
    depth :=fun v =>(cache.val v).2
    depth_root :=fun v h =>by
      rw [depth]
      apply F.depth_root v
      simpa only [parent] using h
    depth_parent :=fun v p h =>by
      rw [depth,depth]
      apply F.depth_parent v p
      simpa only [parent] using h }
  have same : stored=F :=forestRows_ext stored F (funext parent) (funext depth)
  exact ⟨⟨stored,same⟩,cache.trace⟩

@[simp] theorem buildStoredForestRows_val {n : ℕ} (F : RootedForest n)
    (rows : Fin n → Comp (Option (Fin n)×ℕ))
    (correct : ∀v,(rows v).val=(F.parent v,F.depth v)) :
    (buildStoredForestRows F rows correct).val.val=F :=
  (buildStoredForestRows F rows correct).val.property

theorem buildStoredForestRows_cost {n : ℕ} (F : RootedForest n)
    (rows : Fin n → Comp (Option (Fin n)×ℕ))
    (correct : ∀v,(rows v).val=(F.parent v,F.depth v)) :
    (buildStoredForestRows F rows correct).cost=2*n+((List.finRange n).map fun v =>(rows v).cost).sum :=
  buildDependentTable_cost rows
end SSSP.Primitives
