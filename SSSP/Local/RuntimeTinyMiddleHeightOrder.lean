import SSSP.Local.RuntimeTinyHeightBounds
import SSSP.Local.RuntimeMiddleHeightLowerBound
import SSSP.Local.RuntimeTinyMiddleExpansion
import SSSP.Primitives.ForestExpansionHeightOrder

/-! Correct copied height order of the actual tiny-to-middle graft. Tiny roots
are below their cutoff; actual middle attachment parents are above block scale. -/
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
    {tiny : RuntimeTinyJoinForest p prelude} {middle : RuntimeMiddleJoinForest p prelude hlarge representative}
namespace RuntimeTinyMiddleExpansion
variable (out : RuntimeTinyMiddleExpansion tiny middle)

 theorem attachment_height (presence : RuntimeMiddleGridPresence prelude)
    (lower : RuntimeSeparateLowerBound prelude)
    (r : Fin tiny.result.size) (parent : Fin middle.result.size)
    (hp : middle.result.forest.parent (out.expansion.labels.owner r)=some parent) :
    tiny.result.height r≤middle.result.height parent := by
  obtain ⟨s,hs⟩ := tinyMiddleLabels_complete tiny out.tinyLeaves r
  have he := out.expansion.labels.descendant r s hs
  rw [he,out.middleLeaves.property s] at hp
  have ht := tiny.height_le_cutoff representative r s (by rw [out.tinyLeaves.property s] at hs;exact hs)
  exact ht.trans ((prelude.cutoffs.2 (computed.prepared.partition.stateBlock s)).le_scale.trans
    (middle.parent_height_ge_scale presence lower s parent hp))

 theorem raw_height_parent (presence : RuntimeMiddleGridPresence prelude)
    (lower : RuntimeSeparateLowerBound prelude)
    (u parent : Fin (middle.result.size+tiny.result.size))
    (hp : out.expansion.forest.parent u=some parent) :
    out.expansion.height u≤out.expansion.height parent := by
  rw [out.expansion.forest_eq] at hp
  rw [out.expansion.height_eq]
  exact buildExpansionHeights_parent_monotone middle.result.forest tiny.result.forest
    out.expansion.labels.owner tiny.result.height middle.result.height
    (fun v parent hp =>(out.expansion.labels.parent v parent hp).symm)
    (RuntimeTinyMiddleExpansion.root_owner_injective tiny middle out)
    (fun r q _ =>RuntimeTinyMiddleExpansion.attachment_leaf tiny middle out r q)
    middle.height_parent (tiny.height_parent representative)
    (fun r parent _ hp =>out.attachment_height presence lower r parent hp) u parent hp

 theorem raw_parent_positive (u parent : Fin (middle.result.size+tiny.result.size))
    (hp : out.expansion.forest.parent u=some parent) : 0<out.expansion.height parent := by
  rw [out.expansion.forest_eq] at hp
  rw [out.expansion.height_eq]
  exact buildExpansionHeights_parent_positive middle.result.forest tiny.result.forest
    out.expansion.labels.owner tiny.result.height middle.result.height
    (fun v parent hp =>(out.expansion.labels.parent v parent hp).symm)
    (RuntimeTinyMiddleExpansion.root_owner_injective tiny middle out)
    (fun r q _ =>RuntimeTinyMiddleExpansion.attachment_leaf tiny middle out r q)
    (middle.result.parent_height_positive
      (middle.flattened.parent_height_positive (middle.raw.parent_height_positive middle.records_positive)))
    tiny.parent_positive u parent hp

 theorem raw_terminal_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.height (out.expansion.leaf s)=0 := by
  rw [out.expansion.leaf_eq,out.expansion.height_eq,
    buildExpansionHeights_local tiny.result.forest out.expansion.labels.owner tiny.result.height
      (RuntimeTinyMiddleExpansion.root_owner_injective tiny middle out),out.tinyLeaves.property s]
  exact tiny.terminal_height_zero s

 theorem height_parent_strict (presence : RuntimeMiddleGridPresence prelude)
    (lower : RuntimeSeparateLowerBound prelude)
    (u parent : Fin out.expansion.result.size) (hp : out.expansion.result.forest.parent u=some parent) :
    out.expansion.result.height u<out.expansion.result.height parent :=
  out.expansion.result.flattened_height_parent_lt (out.raw_height_parent presence lower)
    out.raw_terminal_zero out.raw_parent_positive u parent hp

 theorem parent_positive (u parent : Fin out.expansion.result.size)
    (hp : out.expansion.result.forest.parent u=some parent) : 0<out.expansion.result.height parent :=
  out.expansion.result.parent_height_positive (out.expansion.flattened.parent_height_positive out.raw_parent_positive) u parent hp

 theorem terminal_height_zero (s : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.result.height (out.expansion.result.terminalLeaf s)=0 := by
  rw [out.expansion.result.height_eq,out.expansion.result.packing.embed_terminalLeaf]
  exact out.raw_terminal_zero s

end RuntimeTinyMiddleExpansion
end SSSP.Local
