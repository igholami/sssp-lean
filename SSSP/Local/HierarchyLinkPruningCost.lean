import SSSP.Local.HierarchyLinkPruningData
import SSSP.Local.HierarchyLinkStreamSemantics

/-! Sum the actually executed projection, MST selection and selected-link
copy traces. Input link length is explicit; it is never assumed bounded. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
attribute [local irreducible] buildHierarchyLinkData buildSpokeSelectedForest

theorem buildStoredHierarchyLinkPruning_cost_sharp {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) :
 ((buildStoredHierarchyLinkPruning H).cost : ℝ)≤
  39000*((H.K : ℝ)+1)+4000*(H.links.length : ℝ)+2048*((H.K : ℝ)+1)*tau (H.K+1) := by
 let projection := buildHierarchyLinkData H
 let selected := buildSpokeSelectedForest (fun i =>(projection.val.records[i.val]).source) (fun i =>(projection.val.records[i.val]).target)
 let links := copySelectedHierarchyLinks projection.val.links projection.val.records selected.val.ids
 have hp := buildHierarchyLinkData_cost H
 have hs := buildSpokeSelectedForest_cost (fun i =>(projection.val.records[i.val]).source) (fun i =>(projection.val.records[i.val]).target)
 have hc := copySelectedHierarchyLinks_cost projection.val.links projection.val.records selected.val.ids
 have hsize := projection.val.size_le
 have hlen := selected.val.length_le
 change projection.cost≤_ at hp
 change (selected.cost : ℝ)≤_ at hs
 change links.cost=3*selected.val.ids.length at hc
 have hpR : (projection.cost : ℝ)≤33000*((H.K : ℝ)+1)+1539*(H.links.length : ℝ) := by
   norm_num [treeQueryOverhead] at hp
   exact_mod_cast hp
 have hcR : (links.cost : ℝ)≤3*(H.K : ℝ) := by
   have hnat : links.cost≤3*H.K := hc.trans_le (Nat.mul_le_mul_left 3 hlen)
   exact_mod_cast hnat
 have hsizeR : (projection.val.records.size : ℝ)≤H.links.length := by exact_mod_cast hsize
 have he : (buildStoredHierarchyLinkPruning H).cost=projection.cost+selected.cost+links.cost := by
   change (projection.trace++selected.trace++links.trace).length=_
   simp only [Comp.cost,List.length_append]
 rw [he]
 generalize hpc : projection.cost=pc at hpR ⊢
 generalize hsc : selected.cost=sc at hs ⊢
 generalize hlc : links.cost=lc at hcR ⊢
 push_cast at hs ⊢
 nlinarith only [hpR,hs,hcR,hsizeR,(Nat.cast_nonneg H.K : (0 : ℝ)≤_),
  (Nat.cast_nonneg H.links.length : (0 : ℝ)≤_)]
theorem buildStoredHierarchyLinkPruning_cost {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) :
 ((buildStoredHierarchyLinkPruning H).cost : ℝ)≤
  40000*((H.K : ℝ)+1)+4000*(H.links.length : ℝ)+2048*((H.K : ℝ)+1)*tau (H.K+1) := by
 have h := buildStoredHierarchyLinkPruning_cost_sharp H
 have hk : (0 : ℝ) ≤ H.K := Nat.cast_nonneg _
 linarith
end SSSP.Local
