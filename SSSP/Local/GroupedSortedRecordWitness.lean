import SSSP.Local.GroupedSortedRecordForest
import SSSP.Primitives.KruskalNodeWitness

/-! Positive query heights of an actual grouped record forest have an actual
record witness in the queried component. No global real sort is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
namespace SortedRecordForestData
variable {n : ℕ} {records : List (LocalJoinRecord n)} (raw : SortedRecordForestData records)

theorem positive_bottleneck_record {β : Type} (group : Fin n→β)
    (stable : ∀r∈records,group r.1=group r.2.1)
    (u v : Fin n) (H : ℝ) (hH : 0<H)
    (hvalue : forestBottleneckValue raw.forest raw.merges.height (enumeratedKruskalLeaf records) u v=(H : WithTop ℝ)) :
    ∃r∈records,r.2.2=H ∧ group r.1=group u := by
  have hheight : raw.merges.height=(buildKruskalMerges (enumeratedKruskalLeaf records)
      (enumerateKruskalEvents records).val).val.height := by
    rw [raw.merges_eq,buildEnumeratedKruskalLeaves_val]
  cases hc : raw.forest.lca (enumeratedKruskalLeaf records u) (enumeratedKruskalLeaf records v) with
  | none =>
    simp only [forestBottleneckValue,hc] at hvalue
    exact False.elim ((ne_of_lt (WithTop.coe_lt_top H)) hvalue.symm)
  | some C =>
    have hh : raw.merges.height C=H := by
      simp only [forestBottleneckValue,hc] at hvalue
      exact WithTop.coe_injective hvalue
    have hnonzero : (buildKruskalMerges (enumeratedKruskalLeaf records)
        (enumerateKruskalEvents records).val).val.height C≠0 := by
      rw [←hheight,hh]
      exact ne_of_gt hH
    obtain ⟨e,he,hn,hweight,hne,hlca⟩ := buildKruskalMerges_nonzero_event_lca_witness
      (enumeratedKruskalLeaf records) (enumeratedKruskalLeaf_injective records)
      (enumerateKruskalEvents records).val (enumerateKruskalEvents_order records)
      (enumerateKruskalEvents_leaf_floor records) raw.forest raw.parent_enumerated C hnonzero
    let r : WeightedMergeRecord n := (e.src,e.dst,e.weight)
    have hr : r∈records := by
      have hm : r∈(enumerateKruskalEvents records).val.map (fun e => (e.src,e.dst,e.weight)) :=
        List.mem_map.mpr ⟨e,he,rfl⟩
      simpa only [enumerateKruskalEvents_records] using hm
    have hsame : raw.forest.sameComponent (enumeratedKruskalLeaf records e.src) (enumeratedKruskalLeaf records u) :=
      (raw.forest.sameComponent_iff_exists_common _ _).mpr
        ⟨C,(raw.forest.lca_is_common_ancestor hlca).1,(raw.forest.lca_is_common_ancestor hc).1⟩
    have hpath := (raw.connected e.src u).mp hsame
    have hgroup : group e.src=group u := by
      apply eqvGen_preserves_group group ?_ hpath
      intro a b hab
      obtain ⟨r,hr,heq⟩ := List.mem_map.mp hab
      cases heq
      exact stable r hr
    exact ⟨r,hr,hweight.trans ((congrFun hheight C).symm.trans hh),hgroup⟩

end SortedRecordForestData
end SSSP.Local
