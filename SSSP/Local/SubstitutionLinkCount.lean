import SSSP.Local.CachedSubstitution

/-! The substituted link list consists of one copy of each partition link and
one copy of each returned capped-atom link. This is a structural output bound,
independent of any operation-budget assumption. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

 theorem assembleSubstitution_links_length {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (cap : (p : Fin PH.numParts)→(hp : PH.isAtom p=true)→CappedAtomHierarchy (PH.atom p hp)) :
    (assembleSubstitution PH cap).val.val.H'.links.length=PH.links.length+
      ((List.finRange PH.numParts).map (fun p =>if hp : PH.isAtom p=true then (cap p hp).H.links.length else 0)).sum := by
  unfold assembleSubstitution
  dsimp only
  simp only [List.length_append,List.length_map,List.length_flatMap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  split <;> simp only [List.length_map,List.length_nil]

 theorem substituteAtomsUsing_links_length {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph)→Comp (LocalHierarchyResult G)) :
    (substituteAtomsUsing PH buildLocal).val.H'.links.length=PH.links.length+
      ((List.finRange PH.numParts).map (fun p =>if hp : PH.isAtom p=true then
        (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val.H.links.length else 0)).sum := by
  rw [substituteAtomsUsing,Comp.bind_val',assembleSubstitution_links_length]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  split
  · rw [buildAtomCapTableUsing_val]
  · rfl

end SSSP.Local
