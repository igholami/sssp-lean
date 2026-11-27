import SSSP.Local.RuntimeTinyJoinForest
import SSSP.Local.RuntimeTinyJoinConnectivity
import SSSP.Local.GroupedSortedRecordForest
import SSSP.Local.TerminalPrunedHeightOrder

/-! Correctness of the actual tiny forest, including exact threshold
connectivity, stored component roots, monotone heights and terminal shape.
No globally sorted-weight premise is used for independent components. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
namespace RuntimeTinyJoinForest
variable (out : RuntimeTinyJoinForest p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)

include representative in
 theorem raw_height_parent
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+out.source.records.length))
    (hp : out.raw.forest.parent u=some parent) : out.raw.merges.height u≤out.raw.merges.height parent :=
  out.raw.grouped_height_parent representative.val
    (RuntimeTinyJoinEvents.group_order p prelude representative out.source)
    (RuntimeTinyJoinEvents.group_stable p prelude representative out.source)
    (RuntimeTinyJoinEvents.records_nonnegative p prelude out.source) u parent hp

include representative in
 theorem flattened_height_parent
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+out.source.records.length))
    (hp : out.flattened.rewired.forest.parent u=some parent) : out.raw.merges.height u≤out.raw.merges.height parent := by
  have hs := KeptForest.rewiredParent_spec out.raw.forest out.flattened.keep u parent
    ((out.flattened.rewired.parent_eq u).symm.trans hp)
  exact forestHeight_ancestor out.raw.forest out.raw.merges.height
    (out.raw_height_parent representative) parent u hs.2.2.1

include representative in
 theorem height_parent (u parent : Fin out.result.size)
    (hp : out.result.forest.parent u=some parent) : out.result.height u≤out.result.height parent :=
  out.result.height_parent (out.flattened_height_parent representative) u parent hp

include representative in
 theorem threshold (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (W : ℝ) (hW : 0≤W) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(W : WithTop ℝ) ↔
      Relation.ReflTransGen (symmetricThresholdRecordEdge out.source.records W) u v := by
  rw [out.bottleneck]
  exact out.raw.grouped_threshold representative.val
    (RuntimeTinyJoinEvents.group_order p prelude representative out.source)
    (RuntimeTinyJoinEvents.group_stable p prelude representative out.source)
    (RuntimeTinyJoinEvents.records_nonnegative p prelude out.source) u v W hW

 theorem sameComponent_raw (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔
      out.raw.forest.sameComponent (enumeratedKruskalLeaf out.source.records u) (enumeratedKruskalLeaf out.source.records v) := by
  rw [←out.flattened.sameComponent]
  have h := out.result.lca_raw u v
  rw [←not_iff_not]
  rw [←out.result.forest.lca_eq_none_iff,←out.flattened.rewired.forest.lca_eq_none_iff]
  rw [←h,Option.map_eq_none_iff]

 theorem root_iff (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.forest.rootOf (out.result.terminalLeaf u)=out.result.forest.rootOf (out.result.terminalLeaf v) ↔
      representative.val u=representative.val v :=
  (out.sameComponent_raw u v).trans ((out.raw.connected u v).trans
    (out.source.union_iff_representative representative u v))

 theorem raw_terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size)
    (u : Fin (computed.prepared.packing.arrays.inverse.size+out.source.records.length)) :
    out.raw.forest.parent u≠some (enumeratedKruskalLeaf out.source.records s) := by
  rw [out.raw.parent_enumerated]
  exact buildKruskalMerges_leaf_noIncoming _ _ (enumerateKruskalEvents_leaf_floor _) s u

 theorem terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size)
    (u : Fin out.result.size) : out.result.forest.parent u≠some (out.result.terminalLeaf s) :=
  out.result.terminal_is_leaf
    (out.flattened.terminal_leaf_preserved out.raw_terminal_leaf) s u

 theorem raw_parent_positive
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+out.source.records.length))
    (hp : out.raw.forest.parent u=some parent) : 0<out.raw.merges.height parent := by
  rw [out.raw.parent_eq,out.raw.merges_eq] at hp
  rw [out.raw.merges_eq]
  apply buildKruskalMerges_parent_height_pos _ _ _ u parent hp
  intro event he
  have hm : (event.src,event.dst,event.weight)∈out.source.records := by
    have hh : (event.src,event.dst,event.weight)∈(enumerateKruskalEvents out.source.records).val.map
        (fun event =>(event.src,event.dst,event.weight)) := List.mem_map.mpr ⟨event,he,rfl⟩
    simpa only [enumerateKruskalEvents_records] using hh
  exact RuntimeTinyJoinEvents.records_positive p prelude out.source _ hm

 theorem flattened_parent_positive
    (u parent : Fin (computed.prepared.packing.arrays.inverse.size+out.source.records.length))
    (hp : out.flattened.rewired.forest.parent u=some parent) : 0<out.raw.merges.height parent := by
  have hs := KeptForest.rewiredParent_spec out.raw.forest out.flattened.keep u parent
    ((out.flattened.rewired.parent_eq u).symm.trans hp)
  have hne : u≠parent := by intro he;subst parent;have hh:=hs.2.2.2;omega
  obtain ⟨child,hchild,_⟩ := TerminalForestPruning.descendant_child out.raw.forest parent u hs.2.2.1 hne
  exact out.raw_parent_positive child parent hchild

 theorem parent_positive (u parent : Fin out.result.size)
    (hp : out.result.forest.parent u=some parent) : 0<out.result.height parent :=
  out.result.parent_height_positive out.flattened_parent_positive u parent hp

 theorem internal_height_positive (u : Fin out.result.size)
    (hn : ∀s,out.result.terminalLeaf s≠u) : 0<out.result.height u := by
  have hc := out.result.nonterminal_children u hn
  cases hchildren : children out.result.forest u with
  | nil => simp only [hchildren,List.length_nil] at hc;omega
  | cons child rest =>
    have hchild : child∈children out.result.forest u := by rw [hchildren];simp
    exact out.parent_positive child u ((mem_children_iff out.result.forest u child).mp hchild)


end RuntimeTinyJoinForest
end SSSP.Local
