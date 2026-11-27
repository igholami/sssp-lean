import SSSP.Local.SortedRecordedJoinForest
import SSSP.Primitives.ForestHeightFlattening
import SSSP.Primitives.TerminalPrunedBottleneck
import SSSP.Primitives.TerminalForestPruningWitnesses

/-! Generic reconstruction on already supplied record order, with terminal
IDs read through a materialized representative table. Real weights are never
resorted. Returned arrays and every construction trace are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def copyRepresentativeLeaf {n k : ℕ} (representative : Fin n→Fin n)
    (leaf : Fin n→Fin k) (v : Fin n) : Comp (Fin k) :=
  Comp.bind (Comp.emit .arrayRead (representative v)) fun representativeId =>
    Comp.bind (Comp.emit .arrayRead (leaf representativeId)) fun terminal =>Comp.emit .arrayWrite terminal

@[simp] theorem copyRepresentativeLeaf_val {n k : ℕ} (representative : Fin n→Fin n)
    (leaf : Fin n→Fin k) (v : Fin n) :
    (copyRepresentativeLeaf representative leaf v).val=leaf (representative v) :=rfl

@[simp] theorem copyRepresentativeLeaf_cost {n k : ℕ} (representative : Fin n→Fin n)
    (leaf : Fin n→Fin k) (v : Fin n) :
    (copyRepresentativeLeaf representative leaf v).cost=3 :=rfl

 theorem buildRepresentativeLeaves_cost {n k : ℕ} (representative : Fin n→Fin n)
    (leaf : Fin n→Fin k) :
    (buildDependentTable (copyRepresentativeLeaf representative leaf)).cost=5*n := by
  rw [buildDependentTable_cost]
  simp only [copyRepresentativeLeaf_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

structure RepresentativeRecordForest {n : ℕ} (records : List (WeightedMergeRecord n))
    (representative : Fin n→Fin n) where
  raw : SortedRecordForestData records
  terminal : Fin n→Fin (n+records.length)
  terminal_eq : ∀v,terminal v=enumeratedKruskalLeaf records (representative v)
  flattened : HeightFlattenedForest raw.forest terminal raw.merges.height
  result : TerminalForestPruning.TerminalPrunedForest flattened.rewired.forest terminal raw.merges.height

noncomputable def buildRepresentativeRecordForest {n : ℕ} (records : List (WeightedMergeRecord n))
    (representative : Fin n→Fin n) : Comp (RepresentativeRecordForest records representative) :=
  Comp.bind (buildSortedRecordForestData records) fun raw =>
    let terminal := buildDependentTable (copyRepresentativeLeaf representative (enumeratedKruskalLeaf records))
    let flat := flattenForestHeights raw.forest terminal.val raw.merges.height
    let pruned := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest terminal.val raw.merges.height
    {val:=⟨raw,terminal.val,by intro v;rw [buildDependentTable_val,copyRepresentativeLeaf_val],flat.val,pruned.val⟩,
      trace:=terminal.trace++flat.trace++pruned.trace}

 theorem buildRepresentativeRecordForest_cost {n : ℕ} (records : List (WeightedMergeRecord n))
    (representative : Fin n→Fin n) (hn : 1≤n) :
    (buildRepresentativeRecordForest records representative).cost≤
      273*records.length+220*n+3*n*ufB1 n+2 := by
  let raw := buildSortedRecordForestData records
  let terminal := buildDependentTable (copyRepresentativeLeaf representative (enumeratedKruskalLeaf records))
  let flat := flattenForestHeights raw.val.forest terminal.val raw.val.merges.height
  let pruned := TerminalForestPruning.buildTerminalPrunedForest flat.val.rewired.forest terminal.val raw.val.merges.height
  have hr := buildSortedRecordForestData_cost records hn
  have ht := buildRepresentativeLeaves_cost representative (enumeratedKruskalLeaf records)
  have hf := flattenForestHeights_cost raw.val.forest terminal.val raw.val.merges.height
  have hp := TerminalForestPruning.buildTerminalPrunedForest_cost flat.val.rewired.forest terminal.val raw.val.merges.height
  change raw.cost≤_ at hr
  change terminal.cost=_ at ht
  change flat.cost≤_ at hf
  change pruned.cost≤_ at hp
  unfold buildRepresentativeRecordForest
  rw [Comp.bind_cost']
  simp only [Comp.cost,List.length_append]
  change raw.cost+(terminal.cost+flat.cost+pruned.cost)≤_
  omega

end SSSP.Local
