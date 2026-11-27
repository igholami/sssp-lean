import SSSP.Local.RuntimeTinyForestStrict
import SSSP.Local.RuntimeMiddleForestSemantics
import SSSP.Local.StoredTerminalLeaves
import SSSP.Primitives.TerminalForestExpansion
import SSSP.Primitives.ForestLeafExpansionLeaves

/-! Execute tiny-to-middle expansion using actual packed terminal tables and
computed tiny component roots. All attachment consistency is derived from the
two implemented forests, and all array/forest construction traces are retained. -/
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
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
    (tiny : RuntimeTinyJoinForest p prelude) (middle : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem tinyMiddleLabels_consistent
    (tinyLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin tiny.result.size //
      ∀v,leaves v=tiny.result.terminalLeaf v})
    (middleLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin middle.result.size //
      ∀v,leaves v=middle.result.terminalLeaf v}) :
    ∀u v,tiny.result.forest.rootOf (tinyLeaves.val u)=tiny.result.forest.rootOf (tinyLeaves.val v) →
      middleLeaves.val u=middleLeaves.val v := by
  intro u v hroot
  rw [tinyLeaves.property u,tinyLeaves.property v] at hroot
  have he := (tiny.root_iff representative u v).mp hroot
  rw [middleLeaves.property u,middleLeaves.property v]
  exact (middle.terminal_eq_iff u v).mpr he

 theorem tinyMiddleLabels_complete
    (tinyLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin tiny.result.size //
      ∀v,leaves v=tiny.result.terminalLeaf v}) :
    ∀u,∃v,tiny.result.forest.IsAncestor u (tinyLeaves.val v) := by
  intro u
  obtain ⟨v,hv⟩ := tiny.terminal_descendant u
  exact ⟨v,by rw [tinyLeaves.property v];exact hv⟩

 theorem tinyMiddleLabels_separate
    (tinyLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin tiny.result.size //
      ∀v,leaves v=tiny.result.terminalLeaf v})
    (middleLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin middle.result.size //
      ∀v,leaves v=middle.result.terminalLeaf v}) :
    ∀u v,middleLeaves.val u=middleLeaves.val v →
      tiny.result.forest.rootOf (tinyLeaves.val u)=tiny.result.forest.rootOf (tinyLeaves.val v) := by
  intro u v he
  rw [middleLeaves.property u,middleLeaves.property v] at he
  have hrep := (middle.terminal_eq_iff u v).mp he
  rw [tinyLeaves.property u,tinyLeaves.property v]
  exact (tiny.root_iff representative u v).mpr hrep

structure RuntimeTinyMiddleExpansion where
  tinyLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin tiny.result.size //
    ∀v,leaves v=tiny.result.terminalLeaf v}
  middleLeaves : {leaves : Fin computed.prepared.packing.arrays.inverse.size→Fin middle.result.size //
    ∀v,leaves v=middle.result.terminalLeaf v}
  expansion : TerminalForestExpansion middle.result.forest tiny.result.forest middle.result.height tiny.result.height
    tinyLeaves.val middleLeaves.val

noncomputable def buildRuntimeTinyMiddleExpansion : Comp (RuntimeTinyMiddleExpansion tiny middle) :=
  let tinyLeaves := TerminalForestPruning.buildStoredTerminalLeaves tiny.result
  let middleLeaves := TerminalForestPruning.buildStoredTerminalLeaves middle.result
  let expanded := buildTerminalForestExpansion middle.result.forest tiny.result.forest middle.result.height tiny.result.height
    tinyLeaves.val.val middleLeaves.val.val
    (tinyMiddleLabels_consistent tiny middle tinyLeaves.val middleLeaves.val)
    (tinyMiddleLabels_complete tiny tinyLeaves.val)
  {val:=⟨tinyLeaves.val,middleLeaves.val,expanded.val⟩,
    trace:=tinyLeaves.trace++middleLeaves.trace++expanded.trace}

 theorem buildRuntimeTinyMiddleExpansion_cost :
    (buildRuntimeTinyMiddleExpansion tiny middle).cost≤871*computed.prepared.packing.arrays.inverse.size+6 := by
  let tinyLeaves := TerminalForestPruning.buildStoredTerminalLeaves tiny.result
  let middleLeaves := TerminalForestPruning.buildStoredTerminalLeaves middle.result
  let expanded := buildTerminalForestExpansion middle.result.forest tiny.result.forest middle.result.height tiny.result.height
    tinyLeaves.val.val middleLeaves.val.val
    (tinyMiddleLabels_consistent tiny middle tinyLeaves.val middleLeaves.val)
    (tinyMiddleLabels_complete tiny tinyLeaves.val)
  have ht := TerminalForestPruning.buildStoredTerminalLeaves_cost tiny.result
  have hm := TerminalForestPruning.buildStoredTerminalLeaves_cost middle.result
  have he := buildTerminalForestExpansion_cost middle.result.forest tiny.result.forest middle.result.height tiny.result.height
    tinyLeaves.val.val middleLeaves.val.val
    (tinyMiddleLabels_consistent tiny middle tinyLeaves.val middleLeaves.val)
    (tinyMiddleLabels_complete tiny tinyLeaves.val)
  have hts := tiny.result.size_le
  have hms := middle.result.size_le
  change tiny.result.packing.size≤_ at hts
  change middle.result.packing.size≤_ at hms
  change tinyLeaves.cost=_ at ht
  change middleLeaves.cost=_ at hm
  change expanded.cost≤_ at he
  unfold buildRuntimeTinyMiddleExpansion
  simp only [Comp.cost,List.length_append]
  change tinyLeaves.cost+middleLeaves.cost+expanded.cost≤_
  omega

namespace RuntimeTinyMiddleExpansion
variable (out : RuntimeTinyMiddleExpansion tiny middle)

 theorem root_owner_injective :
    ∀u v,tiny.result.forest.parent u=none →tiny.result.forest.parent v=none →
      out.expansion.labels.owner u=out.expansion.labels.owner v →u=v := by
  intro u v hu hv he
  exact ForestComponentLabels.roots_injective tiny.result.forest out.tinyLeaves.val out.middleLeaves.val
    out.expansion.labels (tinyMiddleLabels_complete tiny out.tinyLeaves)
    (tinyMiddleLabels_separate tiny middle out.tinyLeaves out.middleLeaves) hu hv he

 theorem attachment_leaf (u : Fin tiny.result.size) :
    ∀v,middle.result.forest.parent v≠some (out.expansion.labels.owner u) := by
  obtain ⟨s,hs⟩ := tinyMiddleLabels_complete tiny out.tinyLeaves u
  have he := out.expansion.labels.descendant u s hs
  rw [he,out.middleLeaves.property s]
  exact middle.terminal_leaf s

 theorem expanded_leaf_injective : Function.Injective out.expansion.leaf := by
  intro u v he
  have himage := ForestLeafExpansion.image_injective tiny.result.forest out.expansion.labels.owner out.root_owner_injective
  have heq : out.tinyLeaves.val u=out.tinyLeaves.val v := himage
    ((out.expansion.leaf_eq u).symm.trans (he.trans (out.expansion.leaf_eq v)))
  apply tiny.terminal_injective
  rw [out.tinyLeaves.property u,out.tinyLeaves.property v] at heq
  exact heq

 theorem terminal_injective : Function.Injective out.expansion.result.terminalLeaf :=
  out.expansion.result.terminalLeaf_injective out.expanded_leaf_injective

 theorem expanded_leaf_is_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,out.expansion.forest.parent u≠some (out.expansion.leaf s) := by
  rw [out.expansion.forest_eq,out.expansion.leaf_eq]
  apply ForestLeafExpansion.image_is_leaf middle.result.forest tiny.result.forest out.expansion.labels.owner
    (fun v parent hp =>(out.expansion.labels.parent v parent hp).symm)
    out.root_owner_injective out.attachment_leaf
  rw [out.tinyLeaves.property s]
  exact tiny.terminal_leaf s

 theorem terminal_leaf (s : Fin computed.prepared.packing.arrays.inverse.size) :
    ∀u,out.expansion.result.forest.parent u≠some (out.expansion.result.terminalLeaf s) :=
  out.expansion.result.terminal_is_leaf
    (out.expansion.flattened.terminal_leaf_preserved out.expanded_leaf_is_leaf) s

 theorem terminal_descendant (u : Fin out.expansion.result.size) :
    ∃v,out.expansion.result.forest.IsAncestor u (out.expansion.result.terminalLeaf v) :=
  out.expansion.result.terminal_descendant u

 theorem size_le : out.expansion.result.size≤2*computed.prepared.packing.arrays.inverse.size :=
  out.expansion.result.size_le

end RuntimeTinyMiddleExpansion
end SSSP.Local
