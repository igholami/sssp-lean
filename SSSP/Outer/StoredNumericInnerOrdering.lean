import SSSP.Outer.StoredNumericEdgeBounds
import SSSP.Outer.StoredNumericSignificantEdges
import SSSP.Local.GridClassificationCounts
import SSSP.Routing.SamplePrimitives
import SSSP.Primitives.EqualWeightClassOrder

/-! Adaptive inner-block ordering. Small streams sort their actual real
weights; larger streams classify on an actual separate doubling grid. Both
backends produce bounded integer keys and copied real merge heights. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps

private theorem traceLengthCost {α : Type} (run : Comp α) : run.trace.length = run.cost := rfl
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

abbrev SeparateNumericBlockGrid (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) :=
  StoredSeparateGrid (outerSeparateSteps D) (prelude.cutoff B) ((prelude.alignment.entry B).map Prod.snd)

noncomputable def buildSeparateNumericBlockGrid (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hns : 2≤columns.counts B.castSucc) :
    Comp (SeparateNumericBlockGrid prelude B) :=
  let cutoff := Comp.emit .arrayRead (prelude.cutoff B)
  let entry := Comp.emitN .arrayRead 3 (prelude.alignment.entry B)
  let stored := buildStoredSeparateGrid (outerSeparateSteps D) cutoff.val
    (numericBlock_cutoff_positive prelude B hns) (entry.val.map Prod.snd)
  {val := stored.val,trace := cutoff.trace++entry.trace++stored.trace}

theorem buildSeparateNumericBlockGrid_cost (prelude : StoredNumericGridPreparation columns base)
    (B : Fin stars.blocks.size) (hns : 2≤columns.counts B.castSucc) :
    (buildSeparateNumericBlockGrid prelude B hns).cost≤100+64*(outerSeparateSteps D) := by
  have hc := buildStoredSeparateGrid_cost (outerSeparateSteps D) (prelude.cutoff B)
    (numericBlock_cutoff_positive prelude B hns) ((prelude.alignment.entry B).map Prod.snd)
  unfold buildSeparateNumericBlockGrid
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
  change 1+3+(buildStoredSeparateGrid _ _ _ _).cost≤_
  omega

structure StoredNumericInnerEvent (prelude : StoredNumericGridPreparation columns base)
    (parts : StoredNumericPartData prelude) where
  original : (B : Fin stars.blocks.size)×StoredNumericSignificantEdge prelude parts B
  classID : Fin (outerSeparateSteps D+1)
  lower : ℝ
  lower_pos : 0<lower
  lower_le : lower≤original.2.weight
  upper_lt : original.2.weight<2*lower

private theorem numericSignificant_positive {prelude : StoredNumericGridPreparation columns base}
    {parts : StoredNumericPartData prelude} {B : Fin stars.blocks.size} (source : StoredNumericSignificantEdge prelude parts B) : 0<source.weight := by
  rw [source.weight_eq]
  exact numericBlockEdge_positive prelude B source.edge

noncomputable def enumerateTinyNumericInnerWithPrev (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) : (sources : List (StoredNumericSignificantEdge prelude parts B)) →
      offset+sources.length ≤ outerSeparateSteps D → Comp (List (StoredNumericInnerEvent prelude parts))
  | [], _ => Comp.pure []
  | source :: rest, hcap => by
      let fields := Comp.emitN .arrayRead 6 source
      let key := nextEqualWeightClass offset previous fields.val.weight
      have hkey := (nextEqualWeightClass_bound offset previous fields.val.weight).2
      have hbound : key.val < outerSeparateSteps D+1 := by
        change (nextEqualWeightClass offset previous fields.val.weight).val < _
        simp only [List.length_cons] at hcap
        omega
      let classID : Fin (outerSeparateSteps D+1) := ⟨key.val,hbound⟩
      let lower := Comp.emit .realCopy fields.val.weight
      let stored := Comp.emitN .arrayWrite 9 ((⟨B,fields.val⟩ : (B : Fin stars.blocks.size) ×
        StoredNumericSignificantEdge prelude parts B), classID, lower.val)
      let previousCopy := Comp.emit .realCopy fields.val.weight
      let tail := enumerateTinyNumericInnerWithPrev B key.val (some previousCopy.val) rest (by
        change (nextEqualWeightClass offset previous fields.val.weight).val+rest.length ≤ _
        simp only [List.length_cons] at hcap
        omega)
      let event : StoredNumericInnerEvent prelude parts := {
        original := stored.val.1
        classID := stored.val.2.1
        lower := stored.val.2.2
        lower_pos := (numericSignificant_positive fields.val)
        lower_le := le_refl _
        upper_lt := by change fields.val.weight < 2*fields.val.weight;linarith [(numericSignificant_positive fields.val)] }
      let output := Comp.emit .arrayWrite (event::tail.val)
      exact {val:=output.val,trace:=fields.trace++key.trace++lower.trace++stored.trace++
        previousCopy.trace++tail.trace++output.trace}

noncomputable def enumerateTinyNumericInner (B : Fin stars.blocks.size)
    (offset : ℕ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) : Comp (List (StoredNumericInnerEvent prelude parts)) :=
  enumerateTinyNumericInnerWithPrev B offset none sources hcap

 theorem enumerateTinyNumericInnerWithPrev_originals (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val.map StoredNumericInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      simp only [enumerateTinyNumericInnerWithPrev,Comp.emit_val,Comp.emitN_val,List.map_cons,ih]

 theorem enumerateTinyNumericInner_originals (B : Fin stars.blocks.size)
    (offset : ℕ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyNumericInner B offset sources hcap).val.map StoredNumericInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) :=
  enumerateTinyNumericInnerWithPrev_originals B offset none sources hcap

 theorem enumerateTinyNumericInnerWithPrev_cost (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyNumericInnerWithPrev B offset previous sources hcap).cost ≤ 22*sources.length := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      have hk := nextEqualWeightClass_cost offset previous source.weight
      unfold enumerateTinyNumericInnerWithPrev
      simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
        List.length_nil,List.length_replicate]
      change 6+(nextEqualWeightClass offset previous source.weight).cost+1+9+1+
        (enumerateTinyNumericInnerWithPrev B _ _ rest _).cost+1 ≤ _
      have ht := ih (nextEqualWeightClass offset previous source.weight).val (some source.weight) (by
        have hb := (nextEqualWeightClass_bound offset previous source.weight).2
        simp only [List.length_cons] at hcap
        omega)
      omega

 theorem enumerateTinyNumericInner_cost (B : Fin stars.blocks.size)
    (offset : ℕ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyNumericInner B offset sources hcap).cost ≤ 22*sources.length :=
  enumerateTinyNumericInnerWithPrev_cost B offset none sources hcap

/-- The keys and heights are exactly those of the audited equality-aware
counter. This connects the executable enumeration to its order specification. -/
 theorem enumerateTinyNumericInnerWithPrev_keys
    (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val.map
      (fun event => (event.classID.val,event.lower)) =
        equalWeightClassSpec offset previous (sources.map StoredNumericSignificantEdge.weight) := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      simp only [enumerateTinyNumericInnerWithPrev,Comp.emit_val,Comp.emitN_val,List.map_cons,
        equalWeightClassSpec,ih]

 theorem enumerateTinyNumericInnerWithPrev_key_order
    (B : Fin stars.blocks.size)
    (offset : ℕ) (previous : Option ℝ) (sources : List (StoredNumericSignificantEdge prelude parts B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D)
    (sorted : (sources.map StoredNumericSignificantEdge.weight).Pairwise (· ≤ ·)) :
    ((enumerateTinyNumericInnerWithPrev B offset previous sources hcap).val.map
      (fun event => (event.classID.val,event.lower))).Pairwise SameClassOrder := by
  rw [enumerateTinyNumericInnerWithPrev_keys]
  exact equalWeightClassSpec_pairwise offset previous _ sorted

noncomputable def classifyGridNumericInner (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (source : StoredNumericSignificantEdge prelude parts B) : Comp (StoredNumericInnerEvent prelude parts) := by
  let fields := Comp.emitN .arrayRead 6 source
  let input : WindowedJoinRecord grid.grid parts.components.size := {
    original := (fields.val.sourcePart, fields.val.targetPart, fields.val.weight)
    lo := 0
    hi := grid.grid.len
    coverage := by
      have hw : prelude.cutoff B ≤ (stars.trees B).data.graph.w source.edge := by
        rw [← source.weight_eq]; exact source.above
      obtain ⟨i, hl, hu⟩ := grid.covers source.weight source.above (by rw [source.weight_eq];exact (numericBlockEdge_separate_top prelude B hns source.edge).le)
      exact ⟨i, hl, hu, Nat.zero_le _, Nat.le_of_lt i.isLt⟩ }
  let classified := classifyWindowedJoinRecord grid.grid input
  let classRead := Comp.emit .arrayRead classified.val.val.classID
  let lower := Comp.emit .arrayRead classified.val.val.lower
  let classID : Fin (outerSeparateSteps D+1) := ⟨classRead.val.val, classRead.val.isLt.trans_le grid.size_le⟩
  let stored := Comp.emitN .arrayWrite 9 ((⟨B,fields.val⟩ : (B : Fin stars.blocks.size) ×
    StoredNumericSignificantEdge prelude parts B), classID, lower.val)
  exact {
    val := {
      original := stored.val.1
      classID := stored.val.2.1
      lower := stored.val.2.2
      lower_pos := by
        change 0 < classified.val.val.lower
        rw [classified.val.val.lower_eq]
        exact grid.grid.base_pos _
      lower_le := classified.val.val.lower_le
      upper_lt := classified.val.val.upper_lt }
    trace := fields.trace ++ classified.trace ++ classRead.trace ++ lower.trace ++ stored.trace }

noncomputable def classifyGridNumericInnerList (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B) :
    List (StoredNumericSignificantEdge prelude parts B) → Comp (List (StoredNumericInnerEvent prelude parts))
  | [] => Comp.pure []
  | source :: rest => Comp.bind (classifyGridNumericInner B hns grid source) fun head =>
      Comp.bind (classifyGridNumericInnerList B hns grid rest) fun tail => Comp.emit .arrayWrite (head :: tail)

structure NumericInnerBlockOrder (B : Fin stars.blocks.size)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) where
  events : List (StoredNumericInnerEvent prelude parts)
  originals_perm : (events.map StoredNumericInnerEvent.original).Perm (sources.map (fun source => ⟨B,source⟩))

@[simp] theorem classifyGridNumericInner_original
    (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (source : StoredNumericSignificantEdge prelude parts B) :
    (classifyGridNumericInner B hns grid source).val.original = ⟨B,source⟩ := rfl

theorem classifyGridNumericInnerList_originals (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (classifyGridNumericInnerList B hns grid sources).val.map StoredNumericInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [classifyGridNumericInnerList, Comp.bind_val', Comp.emit_val, List.map_cons,
      classifyGridNumericInner_original, ih]

theorem classifyGridNumericInner_cost (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (source : StoredNumericSignificantEdge prelude parts B) :
    (classifyGridNumericInner B hns grid source).cost ≤
      44+32*(Nat.clog 2 (outerSeparateSteps D+3)+1) := by
  have hlog := Nat.clog_mono_right 2 (show grid.grid.len+2 ≤ outerSeparateSteps D+3 by have := grid.size_le; omega)
  unfold classifyGridNumericInner
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN,
    List.length_cons, List.length_nil, List.length_replicate]
  have hc : ∀ input : WindowedJoinRecord grid.grid parts.components.size, input.lo = 0 → input.hi = grid.grid.len →
      (classifyWindowedJoinRecord grid.grid input).trace.length ≤
        27+32*(Nat.clog 2 (grid.grid.len+2)+1) := by
    intro input hl hu
    have hh := classifyWindowedJoinRecord_cost grid.grid input
    simpa only [hl, hu, Nat.sub_zero, Comp.cost] using hh
  calc
    _ ≤ 6+(27+32*(Nat.clog 2 (grid.grid.len+2)+1))+1+1+9 := by gcongr; exact hc _ rfl rfl
    _ ≤ _ := by omega

theorem classifyGridNumericInnerList_cost (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc) (grid : SeparateNumericBlockGrid prelude B)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (classifyGridNumericInnerList B hns grid sources).cost ≤
      (45+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have hc := classifyGridNumericInner_cost B hns grid source
    simp only [classifyGridNumericInnerList, Comp.bind_cost', Comp.emit_cost, List.length_cons]
    nlinarith

noncomputable def orderNumericInnerBlock (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    Comp (NumericInnerBlockOrder B sources) := by
  let count := Comp.emit .arrayRead sources.length
  let test := Comp.emit .wordCmp (decide (count.val ≤ outerSeparateSteps D))
  let branch := Comp.emit .branch test.val
  let run : Comp (NumericInnerBlockOrder B sources) := if small : branch.val = true then by
      have hsmall : sources.length ≤ outerSeparateSteps D := of_decide_eq_true small
      let sorted := SSSP.Routing.mergeSortComp (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources
      have hp := SSSP.Routing.mergeSortComp_perm (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources
      have hcap : 0+sorted.val.length ≤ outerSeparateSteps D := by rw [Nat.zero_add, hp.length_eq]; exact hsmall
      let numbered := enumerateTinyNumericInner B 0 sorted.val hcap
      exact {
        val := {
          events := numbered.val
          originals_perm := by
            rw [enumerateTinyNumericInner_originals]
            exact hp.map (fun source => (⟨B,source⟩ : (B : Fin stars.blocks.size) × StoredNumericSignificantEdge prelude parts B)) }
        trace := sorted.trace ++ numbered.trace }
    else by
      let grid := buildSeparateNumericBlockGrid prelude B hns
      let classified := classifyGridNumericInnerList B hns grid.val sources
      exact {
        val := {
          events := classified.val
          originals_perm := by rw [classifyGridNumericInnerList_originals] }
        trace := grid.trace ++ classified.trace }
  exact { val := run.val, trace := count.trace ++ test.trace ++ branch.trace ++ run.trace }

theorem orderNumericInnerBlock_cost (B : Fin stars.blocks.size)
    (hns : 2 ≤ columns.counts B.castSucc)
    (sources : List (StoredNumericSignificantEdge prelude parts B)) :
    (orderNumericInnerBlock B hns sources).cost ≤
      3+(226+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*sources.length := by
  unfold orderNumericInnerBlock
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split
  · rename_i hsmall
    have hs : sources.length ≤ outerSeparateSteps D := of_decide_eq_true hsmall
    have hc := SSSP.Routing.mergeSortComp_cost_le
      (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources
    have hp := SSSP.Routing.mergeSortComp_perm
      (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources
    have hl := Nat.clog_mono_right 2 (show sources.length+2 ≤ outerSeparateSteps D+3 by omega)
    have hmul := Nat.mul_le_mul_right sources.length hl
    simp only [List.length_append, traceLengthCost, Nat.zero_add]
    have hnumber := enumerateTinyNumericInner_cost B 0
      (SSSP.Routing.mergeSortComp (fun source : StoredNumericSignificantEdge prelude parts B => source.weight) sources).val
      (by rw [Nat.zero_add,hp.length_eq];exact hs)
    have hnumber' := hnumber.trans_eq (congrArg (fun len : ℕ => 22*len) hp.length_eq)
    nlinarith
  · rename_i hlarge
    have hs : outerSeparateSteps D < sources.length := by
      have hh : ¬ sources.length ≤ outerSeparateSteps D := by intro h; exact hlarge (decide_eq_true h)
      omega
    have hg := buildSeparateNumericBlockGrid_cost prelude B hns
    have hc := classifyGridNumericInnerList_cost B hns (buildSeparateNumericBlockGrid prelude B hns).val sources
    simp only [List.length_append, traceLengthCost, Nat.zero_add]
    nlinarith

end SSSP.Outer
