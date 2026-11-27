import SSSP.Primitives.KruskalGroupedHeights
import SSSP.Primitives.KruskalGroupedThreshold
import SSSP.Primitives.KruskalEventEnumeration
import SSSP.Primitives.KruskalRecordConnectivity

/-! Erased provenance for the existing enumerated allocation scheme. Each leaf
has its vertex group; each event slot has its source's group. The constructor
executes no additional tag table and no integer-to-real conversion. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def enumeratedKruskalNodeGroup {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n)) (v : Fin (n+records.length)) : Option β :=
  if h : v.val<n then some (group ⟨v.val,h⟩)
  else some (group records[v.val-n].1)

@[simp] theorem enumeratedKruskalNodeGroup_leaf {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n)) (v : Fin n) :
    enumeratedKruskalNodeGroup group records (enumeratedKruskalLeaf records v)=some (group v) := by
  simp only [enumeratedKruskalNodeGroup,enumeratedKruskalLeaf,Fin.val_castAdd,v.isLt,↓reduceDIte]

 theorem enumeratedKruskalNodeGroup_event {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n)) (e : KruskalMergeEvent n (n+records.length))
    (he : e∈(enumerateKruskalEvents records).val) :
    enumeratedKruskalNodeGroup group records e.node=some (group e.src) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  have hir : i<records.length := by simpa only [enumerateKruskalEvents_length] using hi
  have hnode := enumerateKruskalEvents_node_at records i hir
  have hopt := congrArg (fun xs : List (WeightedMergeRecord n) => xs[i]?) (enumerateKruskalEvents_records records)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hir,
    Option.map_some,Option.some.injEq] at hopt
  have hsrc := congrArg Prod.fst hopt
  change ((enumerateKruskalEvents records).val[i]).src=records[i].1 at hsrc
  have hnot : ¬n+i<n := by omega
  simp only [enumeratedKruskalNodeGroup,hnode,hnot,↓reduceDIte,Nat.add_sub_cancel_left]
  rw [hsrc]

 theorem enumerateKruskalEvents_group_stable {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n))
    (stable : ∀r∈records,group r.1=group r.2.1) :
    ∀e∈(enumerateKruskalEvents records).val,group e.src=group e.dst := by
  intro e he
  have hm : (e.src,e.dst,e.weight)∈
      (enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight)) :=
    List.mem_map.mpr ⟨e,he,rfl⟩
  have hm' : (e.src,e.dst,e.weight)∈records := by
    simpa only [enumerateKruskalEvents_records] using hm
  exact stable _ hm'

 theorem enumerateKruskalEvents_group_weight_order {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n))
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2) :
    (enumerateKruskalEvents records).val.Pairwise fun a b => group a.src=group b.src → a.weight≤b.weight := by
  have h : ((enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight))).Pairwise
      (fun a b => group a.1=group b.1 → a.2.2≤b.2.2) := by
    rw [enumerateKruskalEvents_records]
    exact sorted
  exact List.pairwise_map.mp h

 theorem enumeratedKruskalMerges_grouped_heights_monotone {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n))
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2) :
    MergeHeightsMonotone (buildKruskalMerges (enumeratedKruskalLeaf records) (enumerateKruskalEvents records).val).val :=
  buildKruskalMerges_grouped_heights_monotone group (enumeratedKruskalNodeGroup group records)
    (enumeratedKruskalLeaf records) (enumeratedKruskalNodeGroup_leaf group records) _
    (enumerateKruskalEvents_order records) (enumerateKruskalEvents_group_weight_order group records sorted)
    (enumerateKruskalEvents_group_stable group records stable) (enumeratedKruskalNodeGroup_event group records)
    (enumerateKruskalEvents_leaf_floor records) (enumerateKruskalEvents_nonneg records nonnegative)

 theorem enumeratedKruskalMerges_grouped_threshold {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n))
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2)
    (F : RootedForest (n+records.length))
    (hF : F.parent=(buildKruskalMerges (enumeratedKruskalLeaf records) (enumerateKruskalEvents records).val).val.parent)
    (u v : Fin n) (threshold : ℝ) (ht : 0≤threshold) :
    forestBottleneckValue F (buildKruskalMerges (enumeratedKruskalLeaf records)
      (enumerateKruskalEvents records).val).val.height (enumeratedKruskalLeaf records) u v ≤ (threshold : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge records threshold) u v := by
  exact (buildKruskalMerges_grouped_threshold group (enumeratedKruskalLeaf records)
    (enumeratedKruskalLeaf_injective records) _ (enumerateKruskalEvents_order records)
    (enumerateKruskalEvents_group_weight_order group records sorted)
    (enumerateKruskalEvents_group_stable group records stable)
    (enumerateKruskalEvents_nonneg records nonnegative) (enumerateKruskalEvents_leaf_floor records)
    F hF u v threshold ht).trans (enumerated_threshold_connectivity records threshold u v)

/-- Directed strict weighted-record adjacency. -/
def strictWeightedRecordEdge {n : ℕ} (records : List (WeightedMergeRecord n)) (threshold : ℝ)
    (u v : Fin n) : Prop := ∃w,(u,v,w)∈records ∧ w<threshold

 theorem enumerated_strict_union_mem {n : ℕ} (records : List (WeightedMergeRecord n))
    (threshold : ℝ) (u v : Fin n) :
    UFOp.union u v∈kruskalUnionOps ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight<threshold)) ↔
      strictWeightedRecordEdge records threshold u v := by
  constructor
  · intro h
    obtain ⟨event,he,hs,hd⟩ := (kruskalUnionOps_mem _ u v).mp h
    obtain ⟨hm,hw⟩ := List.mem_filter.mp he
    refine ⟨event.weight,?_,of_decide_eq_true hw⟩
    have hrecord : (event.src,event.dst,event.weight)∈
        (enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight)) :=
      List.mem_map.mpr ⟨event,hm,rfl⟩
    rw [enumerateKruskalEvents_records] at hrecord
    simpa only [hs,hd] using hrecord
  · rintro ⟨w,hm,hw⟩
    rw [←enumerateKruskalEvents_records records] at hm
    obtain ⟨event,he,hrecord⟩ := List.mem_map.mp hm
    have hs : event.src=u := congrArg Prod.fst hrecord
    have hd : event.dst=v := congrArg (fun r : WeightedMergeRecord n => r.2.1) hrecord
    have hweight : event.weight=w := congrArg (fun r : WeightedMergeRecord n => r.2.2) hrecord
    exact (kruskalUnionOps_mem _ u v).mpr
      ⟨event,List.mem_filter.mpr ⟨he,by simpa only [hweight] using decide_eq_true hw⟩,hs,hd⟩

 theorem enumerated_strict_connectivity {n : ℕ} (records : List (WeightedMergeRecord n))
    (threshold : ℝ) (u v : Fin n) :
    ufEquiv (kruskalUnionOps ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight<threshold))) u v ↔
      Relation.EqvGen (strictWeightedRecordEdge records threshold) u v := by
  have hedge : (fun a b => UFOp.union a b∈kruskalUnionOps
      ((enumerateKruskalEvents records).val.filter fun e => decide (e.weight<threshold))) =
      strictWeightedRecordEdge records threshold := by
    funext a b
    exact propext (enumerated_strict_union_mem records threshold a b)
  unfold ufEquiv
  rw [hedge]

 theorem enumeratedKruskalMerges_grouped_strict_threshold {n : ℕ} {β : Type} (group : Fin n → β)
    (records : List (WeightedMergeRecord n))
    (sorted : records.Pairwise fun a b => group a.1=group b.1 → a.2.2≤b.2.2)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (nonnegative : ∀r∈records,0≤r.2.2)
    (F : RootedForest (n+records.length))
    (hF : F.parent=(buildKruskalMerges (enumeratedKruskalLeaf records) (enumerateKruskalEvents records).val).val.parent)
    (u v : Fin n) (threshold : ℝ) (ht : 0<threshold) :
    forestBottleneckValue F (buildKruskalMerges (enumeratedKruskalLeaf records)
      (enumerateKruskalEvents records).val).val.height (enumeratedKruskalLeaf records) u v < (threshold : WithTop ℝ) ↔
      Relation.EqvGen (strictWeightedRecordEdge records threshold) u v := by
  exact (buildKruskalMerges_grouped_strict_threshold group (enumeratedKruskalLeaf records)
    (enumeratedKruskalLeaf_injective records) _ (enumerateKruskalEvents_order records)
    (enumerateKruskalEvents_group_weight_order group records sorted)
    (enumerateKruskalEvents_group_stable group records stable)
    (enumerateKruskalEvents_nonneg records nonnegative) (enumerateKruskalEvents_leaf_floor records)
    F hF u v threshold ht).trans (enumerated_strict_connectivity records threshold u v)

end SSSP.Primitives
