import SSSP.Outer.StoredNumericInnerOrdering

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
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

theorem tinyNumericInner_key_le_iff
    (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D)
    (sorted : (sources.map StoredNumericSignificantEdge.weight).Pairwise (· ≤ ·))
    {a b : StoredNumericInnerEvent prelude parts}
    (ha : a∈(enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val)
    (hb : b∈(enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val) :
    a.classID ≤ b.classID ↔ a.lower ≤ b.lower := by
  have hp := enumerateTinyNumericInnerWithPrev_key_order B offset previous sources hcap sorted
  have ha' : (a.classID.val,a.lower) ∈
      ((enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val.map
        (fun event => (event.classID.val,event.lower))) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hb' : (b.classID.val,b.lower) ∈
      ((enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val.map
        (fun event => (event.classID.val,event.lower))) := List.mem_map.mpr ⟨b,hb,rfl⟩
  exact (sameClassOrder_of_pairwise hp ha' hb').1

theorem gridNumericInner_key_lower
    (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (source : StoredNumericSignificantEdge prelude parts B) :
    ∃i : Fin grid.grid.len,
      (classifyGridNumericInner B hns grid source).val.classID.val = i.val ∧
      (classifyGridNumericInner B hns grid source).val.lower = grid.grid.base i := by
  unfold classifyGridNumericInner
  dsimp only [Comp.emit_val,Comp.emitN_val]
  exact ⟨_,rfl,ClassifiedJoinRecord.lower_eq _⟩

 theorem gridNumericInner_key_le_iff
    (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (a b : StoredNumericSignificantEdge prelude parts B) :
    (classifyGridNumericInner B hns grid a).val.classID ≤ (classifyGridNumericInner B hns grid b).val.classID ↔
      (classifyGridNumericInner B hns grid a).val.lower ≤ (classifyGridNumericInner B hns grid b).val.lower := by
  obtain ⟨i,hi,hwi⟩ := gridNumericInner_key_lower B hns grid a
  obtain ⟨j,hj,hwj⟩ := gridNumericInner_key_lower B hns grid b
  change (classifyGridNumericInner B hns grid a).val.classID.val ≤
    (classifyGridNumericInner B hns grid b).val.classID.val ↔ _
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

@[simp] theorem classifyGridNumericInnerList_val
    (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (classifyGridNumericInnerList B hns grid sources).val =
      sources.map (fun source => (classifyGridNumericInner B hns grid source).val) := by
  induction sources with
  | nil => rfl
  | cons source rest ih => simp only [classifyGridNumericInnerList,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

theorem orderNumericInnerBlock_key_le_iff
    (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc)
    (sources : List (StoredNumericSignificantEdge prelude parts B))
    {a b : StoredNumericInnerEvent prelude parts}
    (ha : a∈(orderNumericInnerBlock B hns sources).val.events)
    (hb : b∈(orderNumericInnerBlock B hns sources).val.events) :
    a.classID≤b.classID ↔ a.lower≤b.lower := by
  by_cases small : sources.length ≤ outerSeparateSteps D
  · let sorted := (SSSP.Routing.mergeSortComp (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources).val
    have hlen : sorted.length = sources.length := (SSSP.Routing.mergeSortComp_perm _ _).length_eq
    have hcap : 0+sorted.length ≤ outerSeparateSteps D := by omega
    have hs : (sorted.map StoredNumericSignificantEdge.weight).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact SSSP.Routing.mergeSortComp_sorted _ _
    unfold orderNumericInnerBlock at ha hb
    simp only [Comp.emit_val,small,decide_true,↓reduceDIte] at ha hb
    change a ∈ (enumerateTinyNumericInnerWithPrev B 0 none sorted hcap).val at ha
    change b ∈ (enumerateTinyNumericInnerWithPrev B 0 none sorted hcap).val at hb
    exact tinyNumericInner_key_le_iff B 0 none sorted hcap hs ha hb
  · let grid := (buildSeparateNumericBlockGrid prelude B hns).val
    unfold orderNumericInnerBlock at ha hb
    simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at ha hb
    change a ∈ (classifyGridNumericInnerList B hns grid sources).val at ha
    change b ∈ (classifyGridNumericInnerList B hns grid sources).val at hb
    rw [classifyGridNumericInnerList_val] at ha hb
    obtain ⟨sourceA,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨sourceB,hB,rfl⟩ := List.mem_map.mp hb
    exact gridNumericInner_key_le_iff B hns grid sourceA sourceB

end SSSP.Outer
