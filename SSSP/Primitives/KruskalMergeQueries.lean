import SSSP.Primitives.KruskalMergeConstruction
import SSSP.Primitives.RankedForestConstruction
import SSSP.Primitives.TreeQueries

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure KruskalMergeIndex (n k : ℕ) where
  forest : RootedForest k
  leaf : Fin n → Fin k
  height : Fin k → ℝ
  queries : TreeQueryIndex forest

/-- This query reads both actual leaf identifiers, calls the retained concrete
LCA index, and reads the height stored by the actual merge pass. -/
noncomputable def KruskalMergeIndex.query {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) : Comp (WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (idx.leaf x)) fun u =>
    Comp.bind (Comp.emit .arrayRead (idx.leaf y)) fun v =>
      Comp.bind (idx.queries.queryLCA u v) fun ancestor =>
        Comp.bind (Comp.emit .branch ancestor) fun result =>
          match result with
          | none => Comp.emit .realInf ⊤
          | some w => Comp.bind (Comp.emit .arrayRead (idx.height w)) fun h =>
              Comp.emit .realCopy (h : WithTop ℝ)

theorem KruskalMergeIndex.query_val {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) :
    (idx.query x y).val = match idx.forest.lca (idx.leaf x) (idx.leaf y) with
      | none => ⊤
      | some w => (idx.height w : WithTop ℝ) := by
  simp only [query,Comp.bind_val',Comp.emit_val,TreeQueryIndex.queryLCA_val]
  cases idx.forest.lca (idx.leaf x) (idx.leaf y) <;>
    simp only [Comp.bind_val',Comp.emit_val]

theorem KruskalMergeIndex.query_cost {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) : (idx.query x y).cost ≤ 20 * treeQueryOverhead + 5 := by
  have hc := idx.queries.queryLCA_cost_le (idx.leaf x) (idx.leaf y)
  simp only [query,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost]
  cases (idx.queries.queryLCA (idx.leaf x) (idx.leaf y)).val <;>
    simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost] <;> omega

/-- Real-valued interface for connected query domains. The disconnected
sentinel is decoded by one actual branch and a constant-time real copy. -/
noncomputable def KruskalMergeIndex.queryReal {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) : Comp ℝ :=
  Comp.bind (idx.query x y) fun answer =>
    Comp.bind (Comp.emit .branch answer) fun selected =>
      Comp.emit .realCopy (selected.untopD 0)

theorem KruskalMergeIndex.queryReal_val {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) : (idx.queryReal x y).val = (idx.query x y).val.untopD 0 := by
  simp only [queryReal,Comp.bind_val',Comp.emit_val]

theorem KruskalMergeIndex.queryReal_cost {n k : ℕ} (idx : KruskalMergeIndex n k)
    (x y : Fin n) : (idx.queryReal x y).cost ≤ 20 * treeQueryOverhead + 7 := by
  have h := idx.query_cost x y
  simp only [queryReal,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
  omega

noncomputable def buildKruskalMergeIndex {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    Comp (KruskalMergeIndex n k) := by
  let merges := buildKruskalMerges leaf events
  have hp := buildKruskalMerges_parents leaf events horder hf
  let rank : Fin k → ℕ := fun v => k - v.val
  have hr : ∀ v p, merges.val.parent v = some p → rank p < rank v := by
    intro v p h
    have hh := hp v p h
    dsimp only [rank]
    omega
  let forest := buildRankedForest merges.val.parent rank hr
  let queries := buildTreeQueries forest.val
  exact {val := ⟨forest.val,leaf,merges.val.height,queries.val⟩
         trace := merges.trace ++ forest.trace ++ queries.trace}

@[simp] theorem buildKruskalMergeIndex_parent {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    (buildKruskalMergeIndex leaf events horder hf).val.forest.parent =
      (buildKruskalMerges leaf events).val.parent := rfl

@[simp] theorem buildKruskalMergeIndex_height {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    (buildKruskalMergeIndex leaf events horder hf).val.height =
      (buildKruskalMerges leaf events).val.height := rfl

@[simp] theorem buildKruskalMergeIndex_leaf {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    (buildKruskalMergeIndex leaf events horder hf).val.leaf = leaf := rfl

theorem buildKruskalMergeIndex_cost {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (hn : 1 ≤ n)
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    (buildKruskalMergeIndex leaf events horder hf).cost ≤
      71 * events.length + 3 * n * ufB1 n + 9 * n + 29 * k + 1 +
        1100 * treeQueryOverhead * (k+1) := by
  let merges := buildKruskalMerges leaf events
  have hp := buildKruskalMerges_parents leaf events horder hf
  let rank : Fin k → ℕ := fun v => k - v.val
  have hr : ∀ v p, merges.val.parent v = some p → rank p < rank v := by
    intro v p h
    have hh := hp v p h
    dsimp only [rank]
    omega
  have hm := buildKruskalMerges_cost leaf events hn
  change merges.cost ≤ _ at hm
  have hd := buildRankedForest_cost merges.val.parent rank hr
  have hq := buildTreeQueries_cost_le (buildRankedForest merges.val.parent rank hr).val
  change (merges.trace ++ (buildRankedForest merges.val.parent rank hr).trace ++
    (buildTreeQueries (buildRankedForest merges.val.parent rank hr).val).trace).length ≤ _
  simp only [List.length_append]
  change merges.cost + (buildRankedForest merges.val.parent rank hr).cost +
    (buildTreeQueries (buildRankedForest merges.val.parent rank hr).val).cost ≤ _
  omega

end SSSP.Primitives
