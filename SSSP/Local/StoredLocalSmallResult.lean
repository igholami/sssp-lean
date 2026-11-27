import SSSP.Local.SingleCopyGraphConstruction
import SSSP.Local.SmallStoredHierarchy

/-! Actual bounded-branch LocalHierarchyResult. The graph, selected tree edge
records, hierarchy arrays, ranks and links all retain their computation traces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def smallLocalResultData (G : PosGraph) (D : StateGraph G.toMultigraph)
    (hgraph : D=singleCopyStateGraph G)
    (hierarchy : {H : OrderedHierarchy D // H.c0=2 ∧
      (∀r a : Fin H.K,H.parent r=none → H.isAnc a r → a=r) ∧ H.K≤2*G.n}) : LocalHierarchyResult G := {
  D:=D
  N_le:=by cases hgraph;change G.n≤4*G.n;omega
  copies_per_vertex_le:=by
    intro v
    cases hgraph
    have hle1 : (Finset.univ.filter fun x : Fin (singleCopyStateGraph G).N=>(singleCopyStateGraph G).proj x=v).card≤1 :=
      Finset.card_le_one.mpr (fun a ha b hb=>(Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    omega
  M_le:=by cases hgraph;change 2*G.m≤8*G.m+2*G.n;omega
  H:=hierarchy.val
  c0_eq:=hierarchy.property.1
  isAnc_root:=hierarchy.property.2.1
  nativeEntry:=(SmallStoredForest.storedSingleStateIndex D hgraph).symm
  nativeEntry_proj:=by
    intro v
    cases hgraph
    rfl
  geodesic_realized:=by
    intro s t p hshortest
    cases hgraph
    obtain ⟨q,hqlen,hall⟩ := liftWalkToSingleCopy G p
    exact ⟨t,rfl,q,hqlen⟩ }

noncomputable def constructLocalSmallStored (G : PosGraph) : Comp (LocalHierarchyResult G) :=
  let graph:=buildSingleCopyStateGraph G
  let forest:=buildSmallStoredForest G
  let hierarchy:=forest.val.assembleSmallStoredHierarchy graph.val.val graph.val.property
  ⟨smallLocalResultData G graph.val.val graph.val.property hierarchy.val,graph.trace++forest.trace++hierarchy.trace⟩

 theorem constructLocalSmallStored_cost (G : PosGraph) :
    (constructLocalSmallStored G).cost≤(buildSmallStoredForest G).cost+52*G.m+65*G.n+2 := by
  let forest:=(buildSmallStoredForest G).val
  let graph:=(buildSingleCopyStateGraph G).val
  have hg:=buildSingleCopyStateGraph_cost G
  have hh:=forest.assembleSmallStoredHierarchy_cost graph.val graph.property
  have hn : graph.val.N=G.n := congrArg StateGraph.N graph.property
  have hm : graph.val.M=2*G.m := congrArg StateGraph.M graph.property
  have hk:=forest.result.size_le
  rw [hn,hm] at hh
  simp only [constructLocalSmallStored,Comp.cost,List.length_append]
  change (buildSingleCopyStateGraph G).cost+(buildSmallStoredForest G).cost+
    (forest.assembleSmallStoredHierarchy graph.val graph.property).cost≤_
  simp only [Comp.cost] at hg hh ⊢
  omega
end SSSP.Local
