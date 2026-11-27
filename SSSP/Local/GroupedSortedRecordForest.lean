import SSSP.Local.SortedRecordedJoinForest
import SSSP.Primitives.KruskalEnumeratedGroups
import SSSP.Primitives.KruskalPositiveParents

/-! Correctness adapters for the actual sort-free record forest. Independent
already ordered groups share its single reconstruction pass. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

namespace SortedRecordForestData
variable {n : ℕ} {records : List (LocalJoinRecord n)} (raw : SortedRecordForestData records)

 theorem parent_enumerated : raw.forest.parent=
    (buildKruskalMerges (enumeratedKruskalLeaf records) (enumerateKruskalEvents records).val).val.parent := by
  rw [raw.parent_eq,raw.merges_eq,buildEnumeratedKruskalLeaves_val]

 theorem connected (u v : Fin n) :
    raw.forest.sameComponent (enumeratedKruskalLeaf records u) (enumeratedKruskalLeaf records v) ↔
      ufEquiv (records.map fun r => UFOp.union r.1 r.2.1) u v := by
  have hinv := buildKruskalMerges_componentInv (enumeratedKruskalLeaf records)
    (enumeratedKruskalLeaf_injective records) (enumerateKruskalEvents records).val
    (enumerateKruskalEvents_order records) (enumerateKruskalEvents_leaf_floor records)
  have h := (hinv.rooted_components raw.forest raw.parent_enumerated u v).trans
    (buildKruskalMerges_connected (enumeratedKruskalLeaf records) (enumerateKruskalEvents records).val u v)
  have hops : kruskalUnionOps (enumerateKruskalEvents records).val=
      records.map (fun r => UFOp.union r.1 r.2.1) := by
    have hm := congrArg (List.map (fun r : WeightedMergeRecord n => UFOp.union r.1 r.2.1))
      (enumerateKruskalEvents_records records)
    simpa only [List.map_map,Function.comp_def,kruskalUnionOps] using hm
  exact h.trans (by rw [hops])

 theorem grouped_height_parent {β : Type} (group : Fin n → β)
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2)
    (u p : Fin (n+records.length)) (hp : raw.forest.parent u=some p) :
    raw.merges.height u≤raw.merges.height p := by
  have hm := enumeratedKruskalMerges_grouped_heights_monotone group records sorted stable nonnegative
  rw [raw.parent_enumerated] at hp
  simpa only [raw.merges_eq,buildEnumeratedKruskalLeaves_val] using hm u p hp

 theorem grouped_threshold {β : Type} (group : Fin n → β)
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2)
    (u v : Fin n) (threshold : ℝ) (ht : 0≤threshold) :
    forestBottleneckValue raw.forest raw.merges.height (enumeratedKruskalLeaf records) u v ≤ (threshold : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge records threshold) u v := by
  have h := enumeratedKruskalMerges_grouped_threshold group records sorted stable nonnegative
    raw.forest raw.parent_enumerated u v threshold ht
  simpa only [raw.merges_eq,buildEnumeratedKruskalLeaves_val] using h

 theorem grouped_strict_threshold {β : Type} (group : Fin n → β)
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2)
    (u v : Fin n) (threshold : ℝ) (ht : 0<threshold) :
    forestBottleneckValue raw.forest raw.merges.height (enumeratedKruskalLeaf records) u v < (threshold : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge records threshold) u v := by
  have h := enumeratedKruskalMerges_grouped_strict_threshold group records sorted stable nonnegative
    raw.forest raw.parent_enumerated u v threshold ht
  simpa only [raw.merges_eq,buildEnumeratedKruskalLeaves_val] using h

 theorem leaf_is_leaf (r : Fin n) (u : Fin (n+records.length)) :
    raw.forest.parent u≠some (enumeratedKruskalLeaf records r) := by
  rw [raw.parent_enumerated]
  exact buildKruskalMerges_leaf_noIncoming _ _ (enumerateKruskalEvents_leaf_floor records) r u

 theorem leaf_height_zero (r : Fin n) : raw.merges.height (enumeratedKruskalLeaf records r)=0 := by
  rw [raw.merges_eq,buildEnumeratedKruskalLeaves_val]
  rcases buildKruskalMerges_height_origin_node (enumeratedKruskalLeaf records)
    (enumerateKruskalEvents records).val (enumeratedKruskalLeaf records r) with h|⟨e,he,henode,hh⟩
  · exact h
  · have hf := enumerateKruskalEvents_leaf_floor records e he r
    rw [henode] at hf
    exact False.elim ((lt_irrefl _) hf)

 theorem height_nonnegative (nonnegative : ∀r∈records,0≤r.2.2) : ∀u,0≤raw.merges.height u := by
  rw [raw.merges_eq,buildEnumeratedKruskalLeaves_val]
  exact buildKruskalMerges_height_nonneg _ _ (enumerateKruskalEvents_nonneg records nonnegative)

 theorem parent_height_positive (positive : ∀r∈records,0<r.2.2)
    (u p : Fin (n+records.length)) (hp : raw.forest.parent u=some p) : 0<raw.merges.height p := by
  rw [raw.parent_enumerated] at hp
  rw [raw.merges_eq,buildEnumeratedKruskalLeaves_val]
  apply buildKruskalMerges_parent_height_pos _ _ _ u p hp
  intro e he
  have hm : (e.src,e.dst,e.weight)∈
      (enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight)) :=
    List.mem_map.mpr ⟨e,he,rfl⟩
  rw [enumerateKruskalEvents_records] at hm
  exact positive _ hm

end SortedRecordForestData
end SSSP.Local
