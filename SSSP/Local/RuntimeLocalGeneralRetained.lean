import SSSP.Local.RuntimeLocalRetainedOwners
import SSSP.Local.RuntimeLocalResultFromOwnersCost
import SSSP.Primitives.MSTSelection

/-! Complete general-local execution, consuming the selected original and
reduced tree IDs and the actual owner result at every subsequent stage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical

noncomputable def constructRuntimeLocalGeneralRetained (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (LocalHierarchyResult G) :=
  Comp.bind (buildMSTSelection G.toMultigraph G.connected G.n_pos) fun selected =>
    let T :=selected.tree
    have hmst : T.IsMST :=by
      rw [show T=_ from selected.tree_eq]
      exact buildMST_isMST G.toMultigraph G.connected G.n_pos
    Comp.bind (buildStoredReducedGraph T ⟨0,G.n_pos⟩ selected.selected selected.selected_nodup selected.selected_spec) fun reduced =>
    Comp.bind (buildRetainedLocalOwnerData reduced selected.flags selected.flags_spec) fun owner =>
      buildRuntimeLocalHierarchyResultFromOwners G T owner.owners owner.owner_eq owner.pivots hmst hlarge owner.cuts_complete

attribute [local irreducible] buildMSTSelection buildStoredReducedGraph buildRetainedLocalOwnerData
  buildRuntimeLocalHierarchyResultFromOwners

theorem constructRuntimeLocalGeneralRetained_cost (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    ((constructRuntimeLocalGeneralRetained G hlarge).cost : ℝ)≤
      1500000*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) :=by
  let selected :=buildMSTSelection G.toMultigraph G.connected G.n_pos
  let T :=selected.val.tree
  have hmst : T.IsMST :=by
    rw [show T=_ from selected.val.tree_eq]
    exact buildMST_isMST G.toMultigraph G.connected G.n_pos
  let reduced :=buildStoredReducedGraph T ⟨0,G.n_pos⟩ selected.val.selected selected.val.selected_nodup selected.val.selected_spec
  let owners :=buildRetainedLocalOwnerData reduced.val selected.val.flags selected.val.flags_spec
  let result :=buildRuntimeLocalHierarchyResultFromOwners G T owners.val.owners owners.val.owner_eq
    owners.val.pivots hmst hlarge owners.val.cuts_complete
  have hm :=buildMSTSelection_cost G.toMultigraph G.connected G.n_pos
  change (selected.cost : ℝ)≤2013*((G.m : ℝ)+(G.n : ℝ)*tau G.n) at hm
  have hr :=buildStoredReducedGraph_cost T ⟨0,G.n_pos⟩ selected.val.selected selected.val.selected_nodup selected.val.selected_spec
  change reduced.cost≤(1100*treeQueryOverhead+121)*(G.n+1)+(20*treeQueryOverhead+35)*G.m at hr
  have hQ : treeQueryOverhead=30 :=by norm_num [treeQueryOverhead]
  rw [hQ] at hr
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hr
  have hrR : (reduced.cost : ℝ)≤33121*((G.n : ℝ)+1)+635*(G.m : ℝ) :=by exact_mod_cast hr
  have hred : reduced.val.graph.m≤G.m :=by
    rw [reduced.val.edgeCount_eq]
    change (reducedEdgeList G T).length≤G.m
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  have ho :=buildRetainedLocalOwnerData_cost reduced.val selected.val.flags selected.val.flags_spec
  change owners.cost≤4*reduced.val.graph.m+3000*G.n at ho
  have hoR : (owners.cost : ℝ)≤4*(G.m : ℝ)+3000*(G.n : ℝ) :=by
    exact_mod_cast (ho.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hred) _))
  have hf :=buildRuntimeLocalHierarchyResultFromOwners_cost_sharp G T owners.val.owners
    owners.val.owner_eq owners.val.pivots hmst hlarge owners.val.cuts_complete
  change (result.cost : ℝ)≤603000*(G.m : ℝ)+1350000*(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4))) at hf
  have hc : (constructRuntimeLocalGeneralRetained G hlarge).cost=selected.cost+reduced.cost+owners.cost+result.cost :=by
    unfold constructRuntimeLocalGeneralRetained
    simp only [Comp.bind_cost']
    change selected.cost+(reduced.cost+(owners.cost+result.cost))=_
    omega
  rw [hc]
  push_cast
  have hn1 : (1:ℝ)≤G.n :=by exact_mod_cast G.n_pos
  have hnll :=mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hntau :=mul_le_mul_of_nonneg_left (tau_le_four_loglog G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  generalize hmc : selected.cost=mstCost at hm ⊢
  generalize hrc : reduced.cost=reductionCost at hrR ⊢
  generalize hoc : owners.cost=ownerCost at hoR ⊢
  generalize hfc : result.cost=resultCost at hf ⊢
  nlinarith only [hm,hrR,hoR,hf,hn1,hnll,hntau,Nat.cast_nonneg (α:=ℝ) G.m]

theorem constructRuntimeLocalGeneralRetained_links_length (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    (constructRuntimeLocalGeneralRetained G hlarge).val.H.links.length=
      (constructRuntimeLocalGeneralRetained G hlarge).val.D.M :=by
  unfold constructRuntimeLocalGeneralRetained
  simp only [Comp.bind_val']
  exact buildRuntimeLocalHierarchyResultFromOwners_links_length _ _ _ _ _ _ _ _
end SSSP.Local
