import SSSP.Local.HierarchyLinkStream

/-! Every projected row has one parent group and an original physical link;
every eligible original link between distinct siblings has such a row. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace HierarchyLinkData
variable {phys : Multigraph} {D : StateGraph phys} {H : OrderedHierarchy D} (data : HierarchyLinkData H)

theorem size_le : data.records.size≤H.links.length := by
 have he : data.records.size=((List.finRange data.links.size).filterMap
  (hierarchyLinkProjectionSpec H.toForest H.height H.leaf
   (fun i =>data.links[i.val].x) (fun i =>data.links[i.val].y) (fun i =>data.links[i.val].weight))).length := by
   simpa only [Array.length_toList] using congrArg List.length data.records_eq
 have hs : data.links.size=H.links.length := by simpa only [Array.length_toList] using congrArg List.length data.links_eq
 exact he.le.trans ((List.length_filterMap_le _ _).trans_eq ((List.length_finRange (n:=data.links.size)).trans hs))

theorem record_witness (r : Fin data.records.size) :
 ∃e,hierarchyLinkProjectionSpec H.toForest H.height H.leaf
   (fun i =>data.links[i.val].x) (fun i =>data.links[i.val].y) (fun i =>data.links[i.val].weight) e=some data.records[r.val] := by
 have hm : data.records[r.val]∈data.records.toList := Array.getElem_mem_toList r.isLt
 rw [data.records_eq] at hm
 obtain ⟨e,_,he⟩ := List.mem_filterMap.mp hm
 exact ⟨e,he⟩

theorem record_sound (r : Fin data.records.size) :
 ∃C,(data.records[r.val]).group=some C ∧H.parent (data.records[r.val]).source=some C ∧
  H.parent (data.records[r.val]).target=some C ∧
  H.toForest.IsAncestor (data.records[r.val]).source (H.leaf (data.links[(data.records[r.val]).origin.val]).x) ∧
  H.toForest.IsAncestor (data.records[r.val]).target (H.leaf (data.links[(data.records[r.val]).origin.val]).y) ∧
  (data.records[r.val]).source≠(data.records[r.val]).target ∧
  (data.links[(data.records[r.val]).origin.val]).weight≤H.height C+H.height C := by
 obtain ⟨e,he⟩ := data.record_witness r
 obtain ⟨C,hg,hs,ht,ha,hb,hne,ho,hw⟩ := hierarchyLinkProjectionSpec_witness H.toForest H.height H.leaf
   (fun i =>data.links[i.val].x) (fun i =>data.links[i.val].y) (fun i =>data.links[i.val].weight) e data.records[r.val] he
 refine ⟨C,hg,hs,ht,?_,?_,hne,?_⟩
 · simpa only [ho] using ha
 · simpa only [ho] using hb
 · simpa only [ho] using hw

theorem record_complete (e : Fin data.links.size) (C a b : Fin H.K)
 (ha : H.parent a=some C) (hb : H.parent b=some C) (hne : a≠b)
 (hs : H.toForest.IsAncestor a (H.leaf data.links[e.val].x))
 (ht : H.toForest.IsAncestor b (H.leaf data.links[e.val].y))
 (hw : data.links[e.val].weight≤H.height C+H.height C) :
 ∃r : Fin data.records.size,data.records[r.val]=⟨some C,a,b,e⟩ := by
 have hp := hierarchyLinkProjectionSpec_complete H.toForest H.height H.leaf
   (fun i =>data.links[i.val].x) (fun i =>data.links[i.val].y) (fun i =>data.links[i.val].weight) e C a b ha hb hne hs ht hw
 have hm : (⟨some C,a,b,e⟩ : HierarchyRankRecord data.links.size H.K)∈data.records.toList := by
   rw [data.records_eq]
   exact List.mem_filterMap.mpr ⟨e,List.mem_finRange e,hp⟩
 obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
 exact ⟨⟨i,by simpa only [Array.length_toList] using hi⟩,by simpa using he⟩
end HierarchyLinkData
end SSSP.Local
