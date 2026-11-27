import SSSP.Local.HierarchyLinkStream
import SSSP.Local.SpokeSelectedForest

/-! Execute projection, sibling spanning-forest selection, and copies of the
retained physical link records. All selected link IDs refer to stored arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def copySelectedHierarchyLinks {phys : Multigraph} {D : StateGraph phys}
 {k : ℕ} (links : Array (PhysLink D)) (records : Array (HierarchyRankRecord links.size k)) :
 List (Fin records.size)→Comp (List (PhysLink D))
 | [] =>Comp.pure []
 | e::es =>Comp.bind (Comp.emit .arrayRead records[e.val]) fun row =>
   Comp.bind (Comp.emit .arrayRead links[row.origin.val]) fun link =>
   Comp.bind (copySelectedHierarchyLinks links records es) fun tail =>
   Comp.emit .arrayWrite (link::tail)

theorem copySelectedHierarchyLinks_val {phys : Multigraph} {D : StateGraph phys}
 {k : ℕ} (links : Array (PhysLink D)) (records : Array (HierarchyRankRecord links.size k))
 (es : List (Fin records.size)) :
 (copySelectedHierarchyLinks links records es).val=es.map (fun e =>links[(records[e.val]).origin.val]) := by
 induction es with
 | nil =>rfl
 | cons e es ih =>simp only [copySelectedHierarchyLinks,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

theorem copySelectedHierarchyLinks_cost {phys : Multigraph} {D : StateGraph phys}
 {k : ℕ} (links : Array (PhysLink D)) (records : Array (HierarchyRankRecord links.size k))
 (es : List (Fin records.size)) : (copySelectedHierarchyLinks links records es).cost=3*es.length := by
 induction es with
 | nil =>rfl
 | cons e es ih =>simp only [copySelectedHierarchyLinks,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons];omega

structure StoredHierarchyLinkPruning {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D) where
 projection : HierarchyLinkData H
 selected : SpokeSelectedForest (fun i =>(projection.records[i.val]).source) (fun i =>(projection.records[i.val]).target)
 links : List (PhysLink D)
 links_eq : links=selected.ids.map (fun e =>projection.links[(projection.records[e.val]).origin.val])

noncomputable def buildStoredHierarchyLinkPruning {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) : Comp (StoredHierarchyLinkPruning H) :=
 let projection := buildHierarchyLinkData H
 let selected := buildSpokeSelectedForest (fun i =>(projection.val.records[i.val]).source) (fun i =>(projection.val.records[i.val]).target)
 let links := copySelectedHierarchyLinks projection.val.links projection.val.records selected.val.ids
 {val:=⟨projection.val,selected.val,links.val,copySelectedHierarchyLinks_val _ _ _⟩,
  trace:=projection.trace++selected.trace++links.trace}

namespace StoredHierarchyLinkPruning
variable {phys : Multigraph} {D : StateGraph phys} {H : OrderedHierarchy D} (out : StoredHierarchyLinkPruning H)

theorem length_le : out.links.length≤H.K := by
 rw [out.links_eq,List.length_map]
 exact out.selected.length_le

theorem subset (link : PhysLink D) (he : link∈out.links) : link∈H.links := by
 rw [out.links_eq] at he
 obtain ⟨i,hi,he⟩ := List.mem_map.mp he
 rw [←he,←out.projection.links_eq]
 exact Array.getElem_mem_toList (out.projection.records[i.val]).origin.isLt
end StoredHierarchyLinkPruning
end SSSP.Local
