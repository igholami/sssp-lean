import SSSP.Outer.OuterInnerStreams

/-! Bounds derived from the executed selected-edge scan, adaptive ordering,
cache construction and concatenation. No instruction budget is inserted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

theorem outerInnerBlockOrder_length (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (sources : List (OuterInnerSource p index parts trees B))
    (ordered : OuterInnerBlockOrder B sources) : ordered.events.length = sources.length := by
  have h := ordered.originals_perm.length_eq
  simpa only [List.length_map] using h

theorem buildOuterInnerBlock_length (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (buildOuterInnerBlock p index parts trees B).val.length ≤ (trees B).selected.length := by
  unfold buildOuterInnerBlock
  simp only [Comp.emit_val]
  split
  · simp only [Comp.bind_val',Comp.map]
    rw [outerInnerBlockOrder_length]
    exact readOuterInnerSources_length p index parts trees B _ _ _ _
  · simp only [Comp.pure_val,List.length_nil]
    exact Nat.zero_le _

theorem buildOuterInnerBlock_cost (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (buildOuterInnerBlock p index parts trees B).cost ≤
      8+(225+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*(trees B).selected.length := by
  unfold buildOuterInnerBlock
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i take
    have hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : p.inputs.aligned B = false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases ha : p.inputs.aligned B <;> simp_all
    let sources := readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)
    have hs := readOuterInnerSources_cost p index parts trees B hal hns (trees B).selected (fun _ h => h)
    have hl := readOuterInnerSources_length p index parts trees B hal hns (trees B).selected (fun _ h => h)
    have ho := orderOuterInnerBlock_cost B hns sources.val
    change sources.cost ≤ _ at hs
    change sources.val.length ≤ _ at hl
    have hm := Nat.mul_le_mul_left (210+32*(Nat.clog 2 (outerSeparateSteps D+3)+1)) hl
    change 1+1+1+1+1+(Comp.bind sources (fun records => Comp.map OuterInnerBlockOrder.events
      (orderOuterInnerBlock B hns records))).cost ≤ _
    rw [Comp.bind_cost']
    change 1+1+1+1+1+(sources.cost+(orderOuterInnerBlock B hns sources.val).cost) ≤ _
    nlinarith
  · change 1+1+1+1+1+0 ≤ _
    omega

theorem readOuterInnerBlockCache_cost
    (cache : Fin (outerRadialParams D cert hmst).numBlocks → List (OuterInnerEvent p index parts trees))
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterInnerBlockCache p index parts trees cache blocks).cost =
      blocks.length+2*(blocks.map (fun B => (cache B).length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readOuterInnerBlockCache,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      appendOuterInnerEvents_cost,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem buildOuterInnerStream_length :
    (buildOuterInnerStream p index parts trees).val.events.length ≤
      ((List.finRange _).map (fun B => (trees B).selected.length)).sum := by
  let stream := (buildOuterInnerStream p index parts trees).val
  have h : ∀blocks : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (blocks.flatMap stream.cache).length ≤
        (blocks.map (fun B => (trees B).selected.length)).sum := by
    intro blocks
    induction blocks with
    | nil => rfl
    | cons B rest ih =>
      have hb := buildOuterInnerBlock_length p index parts trees B
      rw [←stream.cache_eq B] at hb
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      omega
  rw [stream.events_eq]
  exact h _

theorem buildOuterInnerStream_cost :
    (buildOuterInnerStream p index parts trees).cost ≤
      11*(outerRadialParams D cert hmst).numBlocks+
        (227+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
          ((List.finRange _).map (fun B => (trees B).selected.length)).sum := by
  let cache := buildDependentTable (buildOuterInnerBlock p index parts trees)
  let blocks := List.finRange (outerRadialParams D cert hmst).numBlocks
  have hb : ∀bs : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (bs.map (fun B => (buildOuterInnerBlock p index parts trees B).cost)).sum ≤
        8*bs.length+(225+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
          (bs.map (fun B => (trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildOuterInnerBlock_cost p index parts trees B
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hl : ∀bs : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (bs.map (fun B => (cache.val B).length)).sum ≤
        (bs.map (fun B => (trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildOuterInnerBlock_length p index parts trees B
      have he : cache.val B = (buildOuterInnerBlock p index parts trees B).val :=
        buildDependentTable_val _ B
      rw [←he] at h
      simp only [List.map_cons,List.sum_cons]
      omega
  have hc : cache.cost ≤ 10*(outerRadialParams D cert hmst).numBlocks+
      (225+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
        (blocks.map (fun B => (trees B).selected.length)).sum := by
    have hh := hb blocks
    simp only [blocks,List.length_finRange] at hh
    change (buildDependentTable _).cost ≤ _
    rw [buildDependentTable_cost]
    dsimp only [blocks]
    omega
  have ha := readOuterInnerBlockCache_cost p index parts trees cache.val blocks
  have hh := hl blocks
  simp only [blocks,List.length_finRange] at ha
  unfold buildOuterInnerStream
  simp only [Comp.cost,List.length_append]
  change cache.cost+(readOuterInnerBlockCache p index parts trees cache.val blocks).cost ≤ _
  nlinarith

end SSSP.Outer
