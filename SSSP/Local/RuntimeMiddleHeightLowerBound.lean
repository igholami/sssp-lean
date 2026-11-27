import SSSP.Local.RuntimeMiddleConnectivity
import SSSP.Local.RuntimeSeparateLowerBound
import SSSP.Primitives.TerminalPrunedNodeWitness
import SSSP.Primitives.EquivalenceIsolatedGroup

/-! Every actual middle parent sits at or above its block's retained scale.
The proof uses separate-grid lower bounds and actual terminal-pair witnesses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem records_ge_scale (lower : RuntimeSeparateLowerBound prelude)
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size) (hr : record∈out.records) :
    (p.scales (computed.prepared.partition.stateBlock record.1)).val≤record.2.2 := by
  rw [out.records_eq] at hr
  obtain ⟨event,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨grid,hgrid⟩ := Option.isSome_iff_exists.mp event.grid_present
  obtain ⟨hi,heq⟩ := event.grid_class grid hgrid
  change (p.scales (computed.prepared.partition.stateBlock event.original.2.source)).val≤event.lower
  rw [RuntimeMiddleJoinEvent.source_block p prelude event,heq]
  exact lower event.original.1 grid hgrid _

 theorem below_scale_eq (lower : RuntimeSeparateLowerBound prelude)
    (B : Fin computed.prepared.partition.size)
    {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (hu : computed.prepared.partition.stateBlock u=B)
    (hpath : Relation.EqvGen (strictWeightedRecordEdge out.records (p.scales B).val) u v) : u=v := by
  apply eqvGen_isolated_group computed.prepared.partition.stateBlock B
    (strictWeightedRecordEdge out.records (p.scales B).val) ?_ ?_ hu hpath
  · intro a b hab
    obtain ⟨w,hw,_⟩ := hab
    exact out.records_stable (a,b,w) hw
  · intro a b hab he
    obtain ⟨w,hw,hlt⟩ := hab
    have hlo := out.records_ge_scale lower (a,b,w) hw
    change (p.scales (computed.prepared.partition.stateBlock a)).val≤w at hlo
    rw [he] at hlo
    exact not_lt_of_ge hlo hlt

 theorem parent_nontrivial (presence : RuntimeMiddleGridPresence prelude)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (parent : Fin out.result.size) (hp : out.result.forest.parent (out.result.terminalLeaf s)=some parent) :
    2≤(computed.trees (computed.prepared.partition.stateBlock s)).block.graph.n := by
  let B := computed.prepared.partition.stateBlock s
  have hn : ∀v,out.result.terminalLeaf v≠parent := by
    intro v he
    exact out.terminal_leaf v (out.result.terminalLeaf s) (hp.trans (congrArg some he.symm))
  obtain ⟨u,v,hlca⟩ := out.result.nonterminal_lca_witness parent hn
  have hc := out.result.forest.lca_is_common_ancestor hlca
  have hs := out.result.forest.isAncestor_parent hp
  have hblock : ∀t,out.result.forest.IsAncestor parent (out.result.terminalLeaf t) →
      computed.prepared.partition.stateBlock t=B := by
    intro t ht
    have he := (out.root_iff presence t s).mp
      ((out.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨parent,ht,hs⟩)
    have ht' := runtimeGlobalTerminalSpec_block p prelude representative t
    have hs' := runtimeGlobalTerminalSpec_block p prelude representative s
    rw [he] at ht'
    exact ht'.symm.trans hs'
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp (hblock u hc.1)
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp (hblock v hc.2)
  by_contra hsmall
  change ¬2≤(computed.trees B).block.graph.n at hsmall
  have hij : i=j := Fin.ext (by have hh:=i.isLt;have hh':=j.isLt;omega)
  have he : u=v := hi.symm.trans ((congrArg (computed.trees B).block.embed hij).trans hj)
  rw [he,out.result.forest.lca_self] at hlca
  exact hn v (Option.some.inj hlca)

 theorem parent_height_ge_scale (presence : RuntimeMiddleGridPresence prelude)
    (lower : RuntimeSeparateLowerBound prelude)
    (s : Fin computed.prepared.packing.arrays.inverse.size)
    (parent : Fin out.result.size) (hp : out.result.forest.parent (out.result.terminalLeaf s)=some parent) :
    (p.scales (computed.prepared.partition.stateBlock s)).val≤out.result.height parent := by
  let B := computed.prepared.partition.stateBlock s
  have hns := out.parent_nontrivial presence s parent hp
  have hnonterminal : ∀v,out.result.terminalLeaf v≠parent := by
    intro v he
    exact out.terminal_leaf v (out.result.terminalLeaf s) (hp.trans (congrArg some he.symm))
  obtain ⟨u,v,hlca⟩ := out.result.nonterminal_lca_witness parent hnonterminal
  have hcommon := out.result.forest.lca_is_common_ancestor hlca
  have hs : out.result.forest.IsAncestor parent (out.result.terminalLeaf s) := out.result.forest.isAncestor_parent hp
  have hglobal : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative s :=
    (out.root_iff presence u s).mp ((out.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨parent,hcommon.1,hs⟩)
  have huB : computed.prepared.partition.stateBlock u=B := by
    have hu := runtimeGlobalTerminalSpec_block p prelude representative u
    have hs := runtimeGlobalTerminalSpec_block p prelude representative s
    rw [hglobal] at hu
    exact hu.symm.trans hs
  have hrepB : computed.prepared.partition.stateBlock (representative.val u)=B :=
    (runtimeTinyRepresentative_block p prelude representative u).trans huB
  have hne : representative.val u≠representative.val v := by
    intro he
    have ht := (out.terminal_eq_iff u v).mpr he
    rw [ht,out.result.forest.lca_self] at hlca
    exact hnonterminal v (Option.some.inj hlca)
  by_contra hlt
  have hh : out.result.height parent<(p.scales B).val := lt_of_not_ge hlt
  have hpath : Relation.EqvGen (strictWeightedRecordEdge out.records (p.scales B).val)
      (representative.val u) (representative.val v) :=
    (out.strict_threshold u v (p.scales B).val (storedRuntimeBlockScale_pos p B hns)).mp
      (by simp only [forestBottleneckValue,hlca,WithTop.coe_lt_coe];exact hh)
  exact hne (out.below_scale_eq lower B hrepB hpath)

end RuntimeMiddleJoinForest
end SSSP.Local
