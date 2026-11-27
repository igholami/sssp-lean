import SSSP.Outer.StoredNumericEdgeBounds
import SSSP.Outer.StoredNumericSignificantEdges
import SSSP.Local.GridClassificationCounts
import SSSP.Local.ClassifiedEventCopies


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

variable {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base)

structure AlignedNumericBlockWindow (prelude : StoredNumericGridPreparation columns base)
    {n : ℕ} (event : WeightedMergeRecord n) where
  input : WindowedJoinRecord prelude.result.support.grid n
  original_eq : input.original = event
  span : input.hi-input.lo ≤ 5*outerFExp D cert+1

noncomputable def readAlignedNumericBlockWindow (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B = true)
    (e : Fin (stars.trees B).data.graph.m)
    (habove : prelude.cutoff B ≤ (stars.trees B).data.graph.w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (stars.trees B).data.graph.w e) :
    Comp (AlignedNumericBlockWindow prelude event) := by
  let entry := Comp.emitN .arrayRead 3 (prelude.alignment.entry B)
  let branch := Comp.emit .branch entry.val
  let run : Comp (AlignedNumericBlockWindow prelude event) := match he : branch.val with
    | none => by
      exact False.elim (by
        have hp := prelude.alignment.supportInputs.aligned_entry B hal
        have he' : prelude.alignment.entry B = none := he
        rw [he'] at hp
        cases hp)
    | some (idx, a) => by
      have he' : prelude.alignment.entry B = some (idx, a) := he
      let range := Comp.emitN .arrayRead 3 (prelude.result.ranges idx).val
      let rangeBranch := Comp.emit .branch range.val
      let out : AlignedNumericBlockWindow prelude event := match hr : rangeBranch.val with
        | none => by
          exact False.elim (by
            obtain ⟨lo, hi, hsome, _⟩ := numericAlignedBlockRange_coverage prelude B hal idx a he' e habove
            have hr' : (prelude.result.ranges idx).val = none := hr
            rw [hr'] at hsome
            cases hsome)
        | some (lo, hi) => by
          have hr' : (prelude.result.ranges idx).val = some (lo, hi) := hr
          exact {
            input := {
              original := event
              lo := lo
              hi := hi
              coverage := by
                obtain ⟨lo', hi', hsome, i, hil, hih, hlo, hhi⟩ :=
                  numericAlignedBlockRange_coverage prelude B hal idx a he' e habove
                rw [hr'] at hsome
                cases hsome
                rw [hweight]
                exact ⟨i, hil, hih, hlo, hhi⟩ }
            original_eq := rfl
            span := (prelude.result.ranges idx).property.2 lo hi hr' }
      exact { val := out, trace := range.trace ++ rangeBranch.trace }
  exact { val := run.val, trace := entry.trace ++ branch.trace ++ run.trace }

theorem readAlignedNumericBlockWindow_cost (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B = true)
    (e : Fin (stars.trees B).data.graph.m)
    (habove : prelude.cutoff B ≤ (stars.trees B).data.graph.w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (stars.trees B).data.graph.w e) :
    (readAlignedNumericBlockWindow prelude B hal e habove event hweight).cost = 8 := by
  unfold readAlignedNumericBlockWindow
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN, List.length_replicate,
    List.length_cons, List.length_nil]
  split
  · contradiction
  · rfl

noncomputable def classifyAlignedNumericBlockRecord (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B = true)
    (e : Fin (stars.trees B).data.graph.m)
    (habove : prelude.cutoff B ≤ (stars.trees B).data.graph.w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (stars.trees B).data.graph.w e) :
    Comp {out : ClassifiedJoinRecord prelude.result.support.grid n // out.original = event} :=
  Comp.bind (readAlignedNumericBlockWindow prelude B hal e habove event hweight) fun window =>
    Comp.map (fun out => ⟨out.val, out.property.trans window.original_eq⟩)
      (classifyWindowedJoinRecord prelude.result.support.grid window.input)

theorem classifyAlignedNumericBlockRecord_cost (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B = true)
    (e : Fin (stars.trees B).data.graph.m)
    (habove : prelude.cutoff B ≤ (stars.trees B).data.graph.w e)
    {n : ℕ} (event : WeightedMergeRecord n)
    (hweight : event.2.2 = (stars.trees B).data.graph.w e) :
    (classifyAlignedNumericBlockRecord prelude B hal e habove event hweight).cost ≤
      35+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) := by
  let window := (readAlignedNumericBlockWindow prelude B hal e habove event hweight).val
  have hs := window.span
  have hl := Nat.clog_mono_right 2 (show window.input.hi-window.input.lo+2 ≤ 5*outerFExp D cert+3 by omega)
  have hc := classifyWindowedJoinRecord_cost prelude.result.support.grid window.input
  simp only [classifyAlignedNumericBlockRecord, Comp.bind_cost', readAlignedNumericBlockWindow_cost]
  change 8+(classifyWindowedJoinRecord prelude.result.support.grid window.input).cost ≤ _
  omega


variable (parts : StoredNumericPartData prelude)

def storedNumericAlignedOriginal {B : Fin stars.blocks.size}
    (source : StoredNumericSignificantEdge prelude parts B) : WeightedMergeRecord (prep.special.size+G.n) :=
  (Fin.castAdd G.n source.source,Fin.castAdd G.n source.target,source.weight)

noncomputable def classifyStoredNumericAlignedSource (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true)
    (source : StoredNumericSignificantEdge prelude parts B) :
    Comp {out : ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n) //
      out.original=storedNumericAlignedOriginal prelude parts source} := by
  let fields := Comp.emitN .arrayRead 6 source
  let src := Comp.emit .wordAdd (Fin.castAdd G.n fields.val.source)
  let dst := Comp.emit .wordAdd (Fin.castAdd G.n fields.val.target)
  let event : WeightedMergeRecord (prep.special.size+G.n) := (src.val,dst.val,fields.val.weight)
  let classified := classifyAlignedNumericBlockRecord prelude B hal source.edge
    (source.weight_eq ▸ source.above) event source.weight_eq
  exact {val := classified.val,trace := fields.trace++src.trace++dst.trace++classified.trace}

 theorem classifyStoredNumericAlignedSource_cost (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true)
    (source : StoredNumericSignificantEdge prelude parts B) :
    (classifyStoredNumericAlignedSource prelude parts B hal source).cost≤
      43+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) := by
  have hc := classifyAlignedNumericBlockRecord_cost prelude B hal source.edge
    (source.weight_eq ▸ source.above) (storedNumericAlignedOriginal prelude parts source) source.weight_eq
  unfold classifyStoredNumericAlignedSource
  simp only [Comp.cost,List.length_append,Comp.emitN,Comp.emit,List.length_replicate,List.length_cons,List.length_nil]
  change 6+1+1+(classifyAlignedNumericBlockRecord _ _ _ _ _ _ _).cost≤_
  change 8+(classifyAlignedNumericBlockRecord prelude B hal source.edge _
    (storedNumericAlignedOriginal prelude parts source) _).cost≤_
  omega

noncomputable def classifyStoredNumericAlignedList (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true) :
    List (StoredNumericSignificantEdge prelude parts B) →
      Comp (List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n)))
  | [] => Comp.pure []
  | source::rest => Comp.bind (classifyStoredNumericAlignedSource prelude parts B hal source) fun head =>
    Comp.bind (classifyStoredNumericAlignedList B hal rest) fun tail =>Comp.emit .arrayWrite (head.val::tail)

 theorem classifyStoredNumericAlignedList_originals (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true) (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (classifyStoredNumericAlignedList prelude parts B hal sources).val.map ClassifiedJoinRecord.original=
      sources.map (storedNumericAlignedOriginal prelude parts) := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [classifyStoredNumericAlignedList,Comp.bind_val',Comp.emit_val,List.map_cons,
      (classifyStoredNumericAlignedSource prelude parts B hal source).val.property,ih]

 theorem classifyStoredNumericAlignedList_cost (B : Fin stars.blocks.size)
    (hal : prelude.alignment.alignment.aligned B=true) (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (classifyStoredNumericAlignedList prelude parts B hal sources).cost≤
      (44+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have hc := classifyStoredNumericAlignedSource_cost prelude parts B hal source
    simp only [classifyStoredNumericAlignedList,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    nlinarith

noncomputable def buildStoredNumericAlignedBlock (B : Fin stars.blocks.size) :
    Comp (List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n))) := by
  let flag := Comp.emit .arrayRead (prelude.alignment.alignment.aligned B)
  let branch := Comp.emit .branch flag.val
  let run := if hal : branch.val=true then
    let selected := Comp.emit .arrayRead (stars.trees B).selection.selected
    let sources := readStoredNumericSignificantEdges prelude parts B selected.val (fun _ h =>h)
    let events := Comp.bind sources (classifyStoredNumericAlignedList prelude parts B hal)
    {val := events.val,trace := selected.trace++events.trace}
    else Comp.pure []
  exact {val := run.val,trace := flag.trace++branch.trace++run.trace}

 theorem buildStoredNumericAlignedBlock_originals (B : Fin stars.blocks.size) :
    (buildStoredNumericAlignedBlock prelude parts B).val.map ClassifiedJoinRecord.original=
      if prelude.alignment.alignment.aligned B then
        (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val.map
          (storedNumericAlignedOriginal prelude parts) else [] := by
  unfold buildStoredNumericAlignedBlock
  simp only [Comp.emit_val,Comp.bind_val']
  split
  · rename_i hal
    exact classifyStoredNumericAlignedList_originals prelude parts B hal _
  · rename_i hal
    rfl

 theorem buildStoredNumericAlignedBlock_cost (B : Fin stars.blocks.size) :
    (buildStoredNumericAlignedBlock prelude parts B).cost≤
      3+(61+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*(stars.trees B).selection.selected.length := by
  unfold buildStoredNumericAlignedBlock
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i hal
    simp only [List.length_append]
    have hc := readStoredNumericSignificantEdges_cost prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have hl := readStoredNumericSignificantEdges_length prelude parts B (stars.trees B).selection.selected (fun _ h =>h)
    have he := classifyStoredNumericAlignedList_cost prelude parts B hal
      (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val
    change 1+1+(1+(Comp.bind (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected _)
      (classifyStoredNumericAlignedList prelude parts B hal)).cost)≤_
    rw [Comp.bind_cost']
    nlinarith
  · change 1+1+0≤_
    omega

noncomputable def buildStoredNumericAlignedClasses : List (Fin stars.blocks.size) →
    Comp (List (ClassifiedJoinRecord prelude.result.support.grid (prep.special.size+G.n)))
  | [] => Comp.pure []
  | B::rest =>Comp.bind (buildStoredNumericAlignedBlock prelude parts B) fun current =>
    Comp.bind (buildStoredNumericAlignedClasses rest) fun tail =>appendClassifiedEvents current tail

 theorem buildStoredNumericAlignedClasses_originals (blocks : List (Fin stars.blocks.size)) :
    (buildStoredNumericAlignedClasses prelude parts blocks).val.map ClassifiedJoinRecord.original=
      blocks.flatMap (fun B => if prelude.alignment.alignment.aligned B then
        (readStoredNumericSignificantEdges prelude parts B (stars.trees B).selection.selected (fun _ h =>h)).val.map
          (storedNumericAlignedOriginal prelude parts) else []) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [buildStoredNumericAlignedClasses,Comp.bind_val',appendClassifiedEvents_val,List.map_append,
      buildStoredNumericAlignedBlock_originals,List.flatMap_cons,ih]

end SSSP.Outer
