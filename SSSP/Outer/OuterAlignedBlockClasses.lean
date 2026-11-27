import SSSP.Outer.OuterAlignedWindows
import SSSP.Local.GridClassificationCounts
import SSSP.Outer.OuterBlockClasses

/-! Aligned block records search only the range of their retained block name.
The window includes the cutoff-class boundary case established separately. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

structure AlignedOuterBlockWindow (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (event : WeightedMergeRecord n) where
  input : WindowedJoinRecord p.support.grid n
  original_eq : input.original = event
  span : input.hi-input.lo ≤ 5*outerFExp D cert+1

noncomputable def readAlignedOuterBlockWindow (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (habove : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    Comp (AlignedOuterBlockWindow p event) := by
  let entry := Comp.emitN .arrayRead 3 (p.entry B)
  let branch := Comp.emit .branch entry.val
  let run : Comp (AlignedOuterBlockWindow p event) := match he : branch.val with
    | none => by
      exact False.elim (by
        have hp := p.aligned_entry B hal
        have he' : p.entry B = none := he
        rw [he'] at hp
        cases hp)
    | some (idx, a) => by
      have he' : p.entry B = some (idx, a) := he
      let range := Comp.emitN .arrayRead 3 (p.ranges idx).val
      let rangeBranch := Comp.emit .branch range.val
      let out : AlignedOuterBlockWindow p event := match hr : rangeBranch.val with
        | none => by
          exact False.elim (by
            obtain ⟨lo, hi, hsome, _⟩ := outerAlignedBlockRange_coverage p B hal idx a he' e habove
            have hr' : (p.ranges idx).val = none := hr
            rw [hr'] at hsome
            cases hsome)
        | some (lo, hi) => by
          have hr' : (p.ranges idx).val = some (lo, hi) := hr
          exact {
            input := {
              original := event
              lo := lo
              hi := hi
              coverage := by
                obtain ⟨lo', hi', hsome, i, hil, hih, hlo, hhi⟩ :=
                  outerAlignedBlockRange_coverage p B hal idx a he' e habove
                rw [hr'] at hsome
                cases hsome
                rw [hweight]
                exact ⟨i, hil, hih, hlo, hhi⟩ }
            original_eq := rfl
            span := (p.ranges idx).property.2 lo hi hr' }
      exact { val := out, trace := range.trace ++ rangeBranch.trace }
  exact { val := run.val, trace := entry.trace ++ branch.trace ++ run.trace }

theorem readAlignedOuterBlockWindow_cost (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (habove : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    (readAlignedOuterBlockWindow p B hal e habove event hweight).cost = 8 := by
  unfold readAlignedOuterBlockWindow
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN, List.length_replicate,
    List.length_cons, List.length_nil]
  split
  · contradiction
  · rfl

noncomputable def classifyAlignedOuterBlockRecord (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (habove : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    Comp {out : ClassifiedJoinRecord p.support.grid n // out.original = event} :=
  Comp.bind (readAlignedOuterBlockWindow p B hal e habove event hweight) fun window =>
    Comp.map (fun out => ⟨out.val, out.property.trans window.original_eq⟩)
      (classifyWindowedJoinRecord p.support.grid window.input)

theorem classifyAlignedOuterBlockRecord_cost (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (habove : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    (classifyAlignedOuterBlockRecord p B hal e habove event hweight).cost ≤
      35+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) := by
  let window := (readAlignedOuterBlockWindow p B hal e habove event hweight).val
  have hs := window.span
  have hl := Nat.clog_mono_right 2 (show window.input.hi-window.input.lo+2 ≤ 5*outerFExp D cert+3 by omega)
  have hc := classifyWindowedJoinRecord_cost p.support.grid window.input
  simp only [classifyAlignedOuterBlockRecord, Comp.bind_cost', readAlignedOuterBlockWindow_cost]
  change 8+(classifyWindowedJoinRecord p.support.grid window.input).cost ≤ _
  omega

noncomputable def classifyOuterNamedBlockEdge (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    Comp {out : Option (ClassifiedJoinRecord p.support.grid (n+G.n)) //
      out.map ClassifiedJoinRecord.original = outerBlockEventAbove p index B e} := by
  let H := blockMultigraph (outerRadialParams D cert hmst) B
  let weight := Comp.emit .arrayRead (H.w e)
  let cutoff := Comp.emit .arrayRead (p.inputs.cutoff B)
  let keep := Comp.realLe cutoff.val weight.val
  let branch := Comp.emit .branch keep.val
  let run : Comp {out : Option (ClassifiedJoinRecord p.support.grid (n+G.n)) //
    out.map ClassifiedJoinRecord.original = outerBlockEventAbove p index B e} :=
    if take : branch.val = true then by
      have hw : p.inputs.cutoff B ≤ H.w e := of_decide_eq_true take
      let u := Comp.emit .arrayRead (H.u e)
      let v := Comp.emit .arrayRead (H.v e)
      let stateU := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B u.val).val))
      let stateV := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B v.val).val))
      let source := Comp.emit .wordAdd (Fin.castAdd G.n stateU.val)
      let target := Comp.emit .wordAdd (Fin.castAdd G.n stateV.val)
      let event : WeightedMergeRecord (n+G.n) := (source.val, target.val, weight.val)
      let classified := classifyAlignedOuterBlockRecord p B hal e hw event rfl
      exact {
        val := ⟨some classified.val.val, by
          simp only [Option.map_some, classified.val.property]
          simp [event, source, target, stateU, stateV, u, v, weight, H,
            outerBlockEventAbove, outerBlockEventRecord, hw, Comp.emit_val]⟩
        trace := u.trace ++ v.trace ++ stateU.trace ++ stateV.trace ++
          source.trace ++ target.trace ++ classified.trace }
    else by
      have hw : ¬ p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e := by
        intro h
        exact take (decide_eq_true h)
      exact Comp.pure ⟨none, by simp only [outerBlockEventAbove, if_neg hw, Option.map_none]⟩
  exact { val := run.val, trace := weight.trace ++ cutoff.trace ++ keep.trace ++ branch.trace ++ run.trace }

theorem classifyOuterNamedBlockEdge_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    (classifyOuterNamedBlockEdge p index B hal e).cost ≤
      45+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) := by
  unfold classifyOuterNamedBlockEdge
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.realLe,
    List.length_cons, List.length_nil]
  split
  · simp only [List.length_append, Comp.emit, List.length_cons, List.length_nil]
    have hc : ∀ (hw : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)
        (event : WeightedMergeRecord (n+G.n)) (he : event.2.2 = (blockMultigraph _ B).w e),
        (classifyAlignedOuterBlockRecord p B hal e hw event he).trace.length ≤
          35+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) :=
      fun hw event he => classifyAlignedOuterBlockRecord_cost p B hal e hw event he
    calc
      _ ≤ 1+1+1+1+(1+1+1+1+1+1+(35+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))) := by
        gcongr
        exact hc _ _ _
      _ = _ := by omega
  · change 1+1+1+1+0 ≤ _
    omega

noncomputable def buildOuterNamedBlockClasses (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true) :
    List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) →
      Comp (List (ClassifiedJoinRecord p.support.grid (n+G.n)))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (classifyOuterNamedBlockEdge p index B hal e) fun head =>
      Comp.bind (buildOuterNamedBlockClasses p index B hal rest) fun tail =>
        match head.val with
        | none => Comp.pure tail
        | some event => Comp.emit .arrayWrite (event :: tail)

theorem buildOuterNamedBlockClasses_originals (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterNamedBlockClasses p index B hal edges).val.map ClassifiedJoinRecord.original =
      edges.filterMap (outerBlockEventAbove p index B) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hp := (classifyOuterNamedBlockEdge p index B hal e).val.property
    simp only [buildOuterNamedBlockClasses, Comp.bind_val', List.filterMap_cons]
    cases he : (classifyOuterNamedBlockEdge p index B hal e).val.val with
    | none => rw [he] at hp; simp only [Option.map_none] at hp; simp only [hp.symm, Comp.pure_val, ih]
    | some event => rw [he] at hp; simp only [Option.map_some] at hp
                    simp only [hp.symm, Comp.emit_val, List.map_cons, ih]

theorem buildOuterNamedBlockClasses_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterNamedBlockClasses p index B hal edges).cost ≤
      (46+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hc := classifyOuterNamedBlockEdge_cost p index B hal e
    simp only [buildOuterNamedBlockClasses, Comp.bind_cost', List.length_cons]
    split <;> simp only [Comp.pure_cost, Comp.emit_cost] <;> nlinarith

theorem buildOuterNamedBlockClasses_length (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst → Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B = true)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (buildOuterNamedBlockClasses p index B hal edges).val.length ≤ edges.length := by
  have hh := congrArg List.length (buildOuterNamedBlockClasses_originals p index B hal edges)
  rw [List.length_map] at hh
  rw [hh]
  exact List.length_filterMap_le _ _

end SSSP.Outer
