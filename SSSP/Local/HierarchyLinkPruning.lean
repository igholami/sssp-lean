import SSSP.Local.HierarchyLinkPruningConnectivity
import SSSP.Local.HierarchyLinkPruningCost
import SSSP.Evaluation.StoredNormalizationInput

/-! Replace only physical links by the actually selected sparse spanning set.
Every hierarchy array and its cached root function is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
namespace StoredHierarchyLinkPruning
variable {phys : Multigraph} {D : StateGraph phys} {H : OrderedHierarchy D}
 (out : StoredHierarchyLinkPruning H)

noncomputable def hierarchy (hc0 : H.c0=2) (hex : H.IsExactAnc) : OrderedHierarchy D :=
 {H with links:=out.links,children_connected:=out.children_connected hc0 hex}

theorem hierarchy_links_length (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (out.hierarchy hc0 hex).links.length≤2*D.N := out.length_le.trans H.K_le_two_mul_N

theorem hierarchy_exactAnc (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (out.hierarchy hc0 hex).IsExactAnc := hex
end StoredHierarchyLinkPruning

noncomputable def buildPrunedOrderedHierarchyCore {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) : Comp (OrderedHierarchy D) :=
 Comp.bind (buildStoredHierarchyLinkPruning H) fun out=>Comp.pure (out.hierarchy hc0 hex)

noncomputable def buildPrunedOrderedHierarchy {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) : Comp (OrderedHierarchy D) :=
 Comp.bind (buildStoredNormalizationInput H hc0) fun prepared =>
   buildPrunedOrderedHierarchyCore prepared.val (prepared.property.symm ▸ hc0) (prepared.property.symm ▸ hex)

theorem buildPrunedOrderedHierarchy_val {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (buildPrunedOrderedHierarchy H hc0 hex).val=(buildPrunedOrderedHierarchyCore H hc0 hex).val := by
 unfold buildPrunedOrderedHierarchy
 rw [Comp.bind_val']
 generalize hp : (buildStoredNormalizationInput H hc0).val=prepared
 rcases prepared with ⟨prepared,heq⟩
 subst prepared
 rfl

theorem buildPrunedOrderedHierarchy_cost_eq {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (buildPrunedOrderedHierarchy H hc0 hex).cost=
   (buildStoredNormalizationInput H hc0).cost+(buildStoredHierarchyLinkPruning H).cost := by
 unfold buildPrunedOrderedHierarchy
 rw [Comp.bind_cost']
 congr 1
 generalize hp : (buildStoredNormalizationInput H hc0).val=prepared
 rcases prepared with ⟨prepared,heq⟩
 subst prepared
 simp only [buildPrunedOrderedHierarchyCore,Comp.bind_cost',Comp.pure_cost,Nat.add_zero]

theorem buildPrunedOrderedHierarchy_links_length {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (buildPrunedOrderedHierarchy H hc0 hex).val.links.length≤2*D.N := by
 rw [buildPrunedOrderedHierarchy_val]
 exact (buildStoredHierarchyLinkPruning H).val.hierarchy_links_length hc0 hex

theorem buildPrunedOrderedHierarchy_exactAnc {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (buildPrunedOrderedHierarchy H hc0 hex).val.IsExactAnc := by
 rw [buildPrunedOrderedHierarchy_val]
 exact hex

theorem buildPrunedOrderedHierarchy_c0 {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 (buildPrunedOrderedHierarchy H hc0 hex).val.c0=H.c0 := by
 rw [buildPrunedOrderedHierarchy_val]
 rfl

theorem buildPrunedOrderedHierarchy_cost {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) (hc0 : H.c0=2) (hex : H.IsExactAnc) :
 ((buildPrunedOrderedHierarchy H hc0 hex).cost : ℝ)≤
 40000*((H.K : ℝ)+1)+4000*(H.links.length : ℝ)+2048*((H.K : ℝ)+1)*tau (H.K+1) := by
 rw [buildPrunedOrderedHierarchy_cost_eq,Nat.cast_add]
 have hp : ((buildStoredNormalizationInput H hc0).cost : ℝ)≤32*(H.K : ℝ) := by
   exact_mod_cast buildStoredNormalizationInput_cost H hc0
 have hc := buildStoredHierarchyLinkPruning_cost_sharp H
 have hk : (0 : ℝ)≤H.K := Nat.cast_nonneg _
 linarith
end SSSP.Local
