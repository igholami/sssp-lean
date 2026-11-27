import SSSP.Outer.OuterInnerOrdering

/-! Integer ordering agrees with the actual copied real heights inside each
block, for both comparison-sorted small streams and separately gridded streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {trees : OuterBlockSelections D cert hmst}

theorem tinyOuterInner_key_le_iff
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D)
    (sorted : (sources.map OuterInnerSource.weight).Pairwise (· ≤ ·))
    {a b : OuterInnerEvent p index parts trees}
    (ha : a∈(enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val)
    (hb : b∈(enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val) :
    a.classID ≤ b.classID ↔ a.lower ≤ b.lower := by
  have hp := enumerateTinyOuterInnerWithPrev_key_order B offset previous sources hcap sorted
  have ha' : (a.classID.val,a.lower) ∈
      ((enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val.map
        (fun event => (event.classID.val,event.lower))) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : (b.classID.val,b.lower) ∈
      ((enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val.map
        (fun event => (event.classID.val,event.lower))) := List.mem_map.mpr ⟨b,hb,rfl⟩
  exact (sameClassOrder_of_pairwise hp ha' hb').1

theorem gridOuterInner_key_lower
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (source : OuterInnerSource p index parts trees B) :
    ∃i : Fin grid.grid.len,
      (classifyGridOuterInner B hns grid source).val.classID.val = i.val ∧
      (classifyGridOuterInner B hns grid source).val.lower = grid.grid.base i := by
  unfold classifyGridOuterInner
  dsimp only [Comp.emit_val,Comp.emitN_val]
  exact ⟨_,rfl,ClassifiedJoinRecord.lower_eq _⟩

 theorem gridOuterInner_key_le_iff
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (a b : OuterInnerSource p index parts trees B) :
    (classifyGridOuterInner B hns grid a).val.classID ≤ (classifyGridOuterInner B hns grid b).val.classID ↔
      (classifyGridOuterInner B hns grid a).val.lower ≤ (classifyGridOuterInner B hns grid b).val.lower := by
  obtain ⟨i,hi,hwi⟩ := gridOuterInner_key_lower B hns grid a
  obtain ⟨j,hj,hwj⟩ := gridOuterInner_key_lower B hns grid b
  change (classifyGridOuterInner B hns grid a).val.classID.val ≤
    (classifyGridOuterInner B hns grid b).val.classID.val ↔ _
  rw [hi,hj,hwi,hwj]
  constructor
  · intro h
    by_cases he : i=j
    · rw [he]
    · have hne : i.val≠j.val := fun heq => he (Fin.ext heq)
      have hlt : i.val < j.val := by omega
      have hgap := grid.grid.base_strictMono hlt
      have hpos := grid.grid.base_pos i
      linarith
  · intro h
    by_contra hn
    have hlt : j.val < i.val := by omega
    have hgap := grid.grid.base_strictMono hlt
    have hpos := grid.grid.base_pos j
    linarith

@[simp] theorem classifyGridOuterInnerList_val
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (sources : List (OuterInnerSource p index parts trees B)) :
    (classifyGridOuterInnerList B hns grid sources).val =
      sources.map (fun source => (classifyGridOuterInner B hns grid source).val) := by
  induction sources with
  | nil => rfl
  | cons source rest ih => simp only [classifyGridOuterInnerList,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

theorem orderOuterInnerBlock_key_le_iff
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B))
    {a b : OuterInnerEvent p index parts trees}
    (ha : a∈(orderOuterInnerBlock B hns sources).val.events)
    (hb : b∈(orderOuterInnerBlock B hns sources).val.events) :
    a.classID≤b.classID ↔ a.lower≤b.lower := by
  by_cases small : sources.length ≤ outerSeparateSteps D
  · let sorted := (SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources).val
    have hlen : sorted.length = sources.length := (SSSP.Routing.mergeSortComp_perm _ _).length_eq
    have hcap : 0+sorted.length ≤ outerSeparateSteps D := by omega
    have hs : (sorted.map OuterInnerSource.weight).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact SSSP.Routing.mergeSortComp_sorted _ _
    unfold orderOuterInnerBlock at ha hb
    simp only [Comp.emit_val,small,decide_true,↓reduceDIte] at ha hb
    change a ∈ (enumerateTinyOuterInnerWithPrev B 0 none sorted hcap).val at ha
    change b ∈ (enumerateTinyOuterInnerWithPrev B 0 none sorted hcap).val at hb
    exact tinyOuterInner_key_le_iff B 0 none sorted hcap hs ha hb
  · let grid := (buildSeparateOuterBlockGrid p B hns).val
    unfold orderOuterInnerBlock at ha hb
    simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at ha hb
    change a ∈ (classifyGridOuterInnerList B hns grid sources).val at ha
    change b ∈ (classifyGridOuterInnerList B hns grid sources).val at hb
    rw [classifyGridOuterInnerList_val] at ha hb
    obtain ⟨sourceA,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨sourceB,hB,rfl⟩ := List.mem_map.mp hb
    exact gridOuterInner_key_le_iff B hns grid sourceA sourceB

end SSSP.Outer
