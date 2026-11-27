import SSSP.Local.ClassedJoinForestShape
import SSSP.Primitives.KruskalNodeWitness
import SSSP.Primitives.TerminalParentLCA

/-! Every actual positive global merge is witnessed by an emitted event. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildClassedJoinForest_nonzero_event_witness {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n))
    (w : Fin (n+(buildClassedJoinForest source).val.records.length))
    (hw : (buildClassedJoinForest source).val.index.height w≠0) :
    ∃event∈source,event.lower=(buildClassedJoinForest source).val.index.height w ∧
      event.original.1≠event.original.2.1 ∧
      (buildClassedJoinForest source).val.index.forest.lca
        ((buildClassedJoinForest source).val.index.leaf event.original.1)
        ((buildClassedJoinForest source).val.index.leaf event.original.2.1)=some w := by
  let out := (buildClassedJoinForest source).val
  have hh : out.index.height=_ := buildClassedJoinForest_height source
  rw [show (buildClassedJoinForest source).val.index.height=_ from hh] at hw
  obtain ⟨e,he,hn,hwf,hne,hl⟩ := buildKruskalMerges_nonzero_event_lca_witness
    (enumeratedKruskalLeaf out.records) (enumeratedKruskalLeaf_injective out.records)
    (enumerateKruskalEvents out.records).val (enumerateKruskalEvents_order out.records)
    (enumerateKruskalEvents_leaf_floor out.records) out.index.forest (buildClassedJoinForest_parent source) w hw
  let record : WeightedMergeRecord n := (e.src,e.dst,e.weight)
  have hr : record∈out.records := by
    have hm : record∈(enumerateKruskalEvents out.records).val.map (fun f => (f.src,f.dst,f.weight)) :=
      List.mem_map.mpr ⟨e,he,rfl⟩
    simpa only [enumerateKruskalEvents_records] using hm
  rw [out.records_eq] at hr
  obtain ⟨event,hm,heq⟩ := List.mem_map.mp hr
  have hs : event.original.1=e.src := congrArg Prod.fst heq
  have ht : event.original.2.1=e.dst := congrArg (fun r : WeightedMergeRecord n => r.2.1) heq
  have hweight : event.lower=e.weight := congrArg (fun r : WeightedMergeRecord n => r.2.2) heq
  refine ⟨event,out.ordered_perm.mem_iff.mp hm,?_,?_,?_⟩
  · exact hweight.trans (hwf.trans (congrFun hh w).symm)
  · simpa only [hs,ht] using hne
  · change out.index.forest.lca (out.index.leaf event.original.1) (out.index.leaf event.original.2.1)=some w
    rw [show out.index.leaf=_ from buildClassedJoinForest_leaf source,hs,ht]
    exact hl

theorem buildClassedJoinForest_leaf_parent_event_witness {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u : Fin n)
    (p : Fin (n+(buildClassedJoinForest source).val.records.length))
    (hp : (buildClassedJoinForest source).val.index.forest.parent
      ((buildClassedJoinForest source).val.index.leaf u)=some p) :
    ∃e∈source,∃v : Fin n,(v=e.original.1 ∨ v=e.original.2.1) ∧ v≠u ∧
      (buildClassedJoinForest source).val.index.forest.lca
      ((buildClassedJoinForest source).val.index.leaf u)
      ((buildClassedJoinForest source).val.index.leaf v)=some p := by
  let out := (buildClassedJoinForest source).val
  have hpos : 0<out.index.height p := buildClassedJoinForest_parent_positive source _ _ hp
  obtain ⟨e,he,hw,hne,hl⟩ := buildClassedJoinForest_nonzero_event_witness source p (ne_of_gt hpos)
  have ha := out.index.forest.lca_is_common_ancestor hl
  have hinj := buildClassedJoinForest_leaf_injective source
  have hleaf := buildClassedJoinForest_leaf_is_leaf source u
  by_cases hu : u=e.original.1
  · refine ⟨e,he,e.original.2.1,Or.inr rfl,by rw [hu];exact Ne.symm hne,?_⟩
    exact leaf_parent_lca out.index.forest hp hleaf (fun h => hne (hu.symm.trans (hinj h))) ha.2
  · exact ⟨e,he,e.original.1,Or.inl rfl,Ne.symm hu,leaf_parent_lca out.index.forest hp hleaf (fun h => hu (hinj h)) ha.1⟩

theorem buildClassedJoinForest_leaf_parent_witness {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u : Fin n)
    (p : Fin (n+(buildClassedJoinForest source).val.records.length))
    (hp : (buildClassedJoinForest source).val.index.forest.parent
      ((buildClassedJoinForest source).val.index.leaf u)=some p) :
    ∃v : Fin n,u≠v ∧ (buildClassedJoinForest source).val.index.forest.lca
      ((buildClassedJoinForest source).val.index.leaf u)
      ((buildClassedJoinForest source).val.index.leaf v)=some p := by
  obtain ⟨e,he,v,hv,hne,hlca⟩ := buildClassedJoinForest_leaf_parent_event_witness source u p hp
  exact ⟨v,Ne.symm hne,hlca⟩

end SSSP.Local
