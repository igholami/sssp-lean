import SSSP.Outer.OuterBlockGrids
import SSSP.Local.GridClassificationCounts
import SSSP.Local.ClassOrderReconstructionCost

/-! Read selected block-MST edge IDs, discard edges already internal to the
subthreshold parts, and classify the remaining actual edge records. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def outerBlockEventRecord {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) : WeightedMergeRecord (n+G.n) :=
  (Fin.castAdd G.n (index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val)),
   Fin.castAdd G.n (index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)),
   (blockMultigraph (outerRadialParams D cert hmst) B).w e)

noncomputable def outerBlockEventAbove (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) : Option (WeightedMergeRecord (n+G.n)) :=
  if p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e then
    some (outerBlockEventRecord index B e) else none

noncomputable def classifyOuterBlockGridEdge (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : ∀ e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e →
      ∃ i : Fin grid.len, grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
        (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*grid.base i)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    Comp {out : Option (ClassifiedJoinRecord grid (n+G.n)) //
      out.map ClassifiedJoinRecord.original = outerBlockEventAbove p index B e} := by
  let H := blockMultigraph (outerRadialParams D cert hmst) B
  let w := Comp.emit .arrayRead (H.w e)
  let cutoff := Comp.emit .arrayRead (p.inputs.cutoff B)
  let keep := Comp.realLe cutoff.val w.val
  let branch := Comp.emit .branch keep.val
  let run : Comp {out : Option (ClassifiedJoinRecord grid (n+G.n)) //
    out.map ClassifiedJoinRecord.original = outerBlockEventAbove p index B e} :=
    if take : branch.val = true then by
      have hw : p.inputs.cutoff B ≤ H.w e := of_decide_eq_true take
      let u := Comp.emit .arrayRead (H.u e)
      let v := Comp.emit .arrayRead (H.v e)
      let stateU := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B u.val).val))
      let stateV := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B v.val).val))
      let source := Comp.emit .wordAdd (Fin.castAdd G.n stateU.val)
      let target := Comp.emit .wordAdd (Fin.castAdd G.n stateV.val)
      let input : WindowedJoinRecord grid (n+G.n) := {
        original := (source.val, target.val, w.val)
        lo := 0
        hi := grid.len
        coverage := by
          obtain ⟨i, hl, hu⟩ := hcover e hw
          exact ⟨i, hl, hu, Nat.zero_le _, Nat.le_of_lt i.isLt⟩ }
      let classified := classifyWindowedJoinRecord grid input
      exact {
        val := ⟨some classified.val.val, by
          simp only [Option.map_some, classified.val.property]
          simp [input, source, target, stateU, stateV, u, v, w, H,
            outerBlockEventAbove, outerBlockEventRecord, hw, Comp.emit_val]⟩
        trace := u.trace ++ v.trace ++ stateU.trace ++ stateV.trace ++
          source.trace ++ target.trace ++ classified.trace }
    else by
      have hw : ¬ p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e := by
        intro h
        exact take (decide_eq_true h)
      exact Comp.pure ⟨none, by simp only [outerBlockEventAbove, if_neg hw, Option.map_none]⟩
  exact { val := run.val, trace := w.trace ++ cutoff.trace ++ keep.trace ++ branch.trace ++ run.trace }

theorem classifyOuterBlockGridEdge_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : ∀ e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e →
      ∃ i : Fin grid.len, grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
        (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*grid.base i)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    (classifyOuterBlockGridEdge p index B grid hcover e).cost ≤
      37+32*(Nat.clog 2 (grid.len+2)+1) := by
  unfold classifyOuterBlockGridEdge
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.realLe,
    List.length_cons, List.length_nil]
  split
  · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
    have hc : ∀ input : WindowedJoinRecord grid (n+G.n), input.lo = 0 → input.hi = grid.len →
        (classifyWindowedJoinRecord grid input).trace.length ≤ 27+32*(Nat.clog 2 (grid.len+2)+1) := by
      intro input hl hu
      have hh := classifyWindowedJoinRecord_cost grid input
      simpa only [hl, hu, Nat.sub_zero, Comp.cost] using hh
    calc
      _ ≤ 1+1+1+1+(1+1+1+1+1+1+(27+32*(Nat.clog 2 (grid.len+2)+1))) := by
        gcongr
        exact hc _ rfl rfl
      _ = _ := by omega
  · change 1+1+1+1+0 ≤ _
    omega

abbrev OuterBlockGridCoverage (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid) : Prop :=
  ∀ e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
    p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e →
    ∃ i : Fin grid.len, grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
      (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*grid.base i

noncomputable def buildOuterBlockGridClasses (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : OuterBlockGridCoverage p B grid) :
    List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) →
      Comp (List (ClassifiedJoinRecord grid (n+G.n)))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (classifyOuterBlockGridEdge p index B grid hcover e) fun head =>
      Comp.bind (buildOuterBlockGridClasses p index B grid hcover rest) fun tail =>
        match head.val with
        | none => Comp.pure tail
        | some event => Comp.emit .arrayWrite (event :: tail)

theorem buildOuterBlockGridClasses_originals (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : OuterBlockGridCoverage p B grid)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterBlockGridClasses p index B grid hcover edges).val.map ClassifiedJoinRecord.original =
      edges.filterMap (outerBlockEventAbove p index B) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hp := (classifyOuterBlockGridEdge p index B grid hcover e).val.property
    simp only [buildOuterBlockGridClasses, Comp.bind_val', List.filterMap_cons]
    cases he : (classifyOuterBlockGridEdge p index B grid hcover e).val.val with
    | none =>
      rw [he] at hp
      simp only [Option.map_none] at hp
      simp only [hp.symm, Comp.pure_val, ih]
    | some event =>
      rw [he] at hp
      simp only [Option.map_some] at hp
      simp only [hp.symm, Comp.emit_val, List.map_cons, ih]

theorem buildOuterBlockGridClasses_length (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : OuterBlockGridCoverage p B grid)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterBlockGridClasses p index B grid hcover edges).val.length ≤ edges.length := by
  have hh := congrArg List.length (buildOuterBlockGridClasses_originals p index B grid hcover edges)
  rw [List.length_map] at hh
  rw [hh]
  exact List.length_filterMap_le _ _

theorem buildOuterBlockGridClasses_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (grid : DoublingGrid)
    (hcover : OuterBlockGridCoverage p B grid)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterBlockGridClasses p index B grid hcover edges).cost ≤
      (38+32*(Nat.clog 2 (grid.len+2)+1))*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hc := classifyOuterBlockGridEdge_cost p index B grid hcover e
    simp only [buildOuterBlockGridClasses, Comp.bind_cost', List.length_cons]
    split <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> nlinarith

theorem outerAlignedBlockCoverage (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (haligned : p.inputs.aligned B = true) :
    OuterBlockGridCoverage p B p.support.grid := by
  intro e he
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  have ha : ctx.blkAligned B := haligned
  have hc := ctx.glob_covers_aligned_edge B ha e he
  change ∃ i : Fin p.inputs.grid.len, p.inputs.grid.base i ≤ _ ∧ _ < 2*p.inputs.grid.base i at hc
  rw [p.grid_eq] at hc
  exact hc

end SSSP.Outer
