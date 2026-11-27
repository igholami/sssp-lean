import SSSP.Local.RuntimeMiddleJoinClasses

/-! Integer key order agrees with stored rounded heights inside each actual
block. Distinct blocks are independent, so no real sort of their union is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

namespace RuntimeMiddleJoinEvent

 def rounded (event : RuntimeMiddleJoinEvent p prelude) : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size :=
  (event.original.2.source,event.original.2.target,event.lower)

 theorem source_block (event : RuntimeMiddleJoinEvent p prelude) :
    computed.prepared.partition.stateBlock event.original.2.source=event.original.1 := by
  rw [event.original.2.source_eq]
  exact ((computed.trees event.original.1).block.range_iff _).mpr ⟨_,rfl⟩

 theorem target_block (event : RuntimeMiddleJoinEvent p prelude) :
    computed.prepared.partition.stateBlock event.original.2.target=event.original.1 := by
  rw [event.original.2.target_eq]
  exact ((computed.trees event.original.1).block.range_iff _).mpr ⟨_,rfl⟩

 theorem same_block_height_le (a b : RuntimeMiddleJoinEvent p prelude)
    (hblock : a.original.1=b.original.1) (hkey : a.classID≤b.classID) : a.lower≤b.lower := by
  rcases a with ⟨⟨B,sourceA⟩,classA,lowerA,hposA,hleA,huA,hgridA,halA,hpresentA⟩
  rcases b with ⟨⟨C,sourceB⟩,classB,lowerB,hposB,hleB,huB,hgridB,halB,hpresentB⟩
  change B=C at hblock
  subst C
  cases hg : prelude.separate B with
  | none => simp only [hg,Option.isSome_none,Bool.false_eq_true] at hpresentA
  | some grid =>
    obtain ⟨hi,hA⟩ := hgridA grid hg
    obtain ⟨hj,hB⟩ := hgridB grid hg
    change lowerA≤lowerB
    rw [hA,hB]
    have hkeys : classA.val≤classB.val := hkey
    by_cases he : classA.val=classB.val
    · exact (congrArg grid.grid.base (Fin.ext he)).le
    · have hlt : classA.val<classB.val := by omega
      have hgap := grid.grid.base_strictMono (i:=⟨classA.val,hi⟩) (j:=⟨classB.val,hj⟩) hlt
      have hpositive := grid.grid.base_pos ⟨classA.val,hi⟩
      linarith

end RuntimeMiddleJoinEvent

 theorem runtimeMiddleRounded_group_order (events : List (RuntimeMiddleJoinEvent p prelude))
    (hs : events.Pairwise (fun a b =>a.classID≤b.classID)) :
    (events.map (RuntimeMiddleJoinEvent.rounded p prelude)).Pairwise (fun a b =>
      computed.prepared.partition.stateBlock a.1=computed.prepared.partition.stateBlock b.1 →a.2.2≤b.2.2) := by
  rw [List.pairwise_map]
  apply hs.imp
  intro a b hab hsame
  have hblock : a.original.1=b.original.1 :=
    (RuntimeMiddleJoinEvent.source_block p prelude a).symm.trans
      (hsame.trans (RuntimeMiddleJoinEvent.source_block p prelude b))
  exact RuntimeMiddleJoinEvent.same_block_height_le p prelude a b hblock hab

 theorem runtimeMiddleRounded_group_stable (events : List (RuntimeMiddleJoinEvent p prelude))
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈events.map (RuntimeMiddleJoinEvent.rounded p prelude)) :
    computed.prepared.partition.stateBlock record.1=computed.prepared.partition.stateBlock record.2.1 := by
  obtain ⟨event,_,rfl⟩ := List.mem_map.mp hr
  exact (RuntimeMiddleJoinEvent.source_block p prelude event).trans
    (RuntimeMiddleJoinEvent.target_block p prelude event).symm

 theorem runtimeMiddleRounded_positive (events : List (RuntimeMiddleJoinEvent p prelude))
    (record : WeightedMergeRecord computed.prepared.packing.arrays.inverse.size)
    (hr : record∈events.map (RuntimeMiddleJoinEvent.rounded p prelude)) : 0<record.2.2 := by
  obtain ⟨event,_,rfl⟩ := List.mem_map.mp hr
  exact event.lower_pos

end SSSP.Local
