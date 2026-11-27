import SSSP.Outer.OuterInnerSources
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
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {trees : OuterBlockSelections D cert hmst}

noncomputable def enumerateTinyOuterInnerWithPrev (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) : (sources : List (OuterInnerSource p index parts trees B)) →
      offset+sources.length ≤ outerSeparateSteps D → Comp (List (OuterInnerEvent p index parts trees))
  | [], _ => Comp.pure []
  | source :: rest, hcap => by
      let fields := Comp.emitN .arrayRead 4 source
      let key := nextEqualWeightClass offset previous fields.val.weight
      have hkey := (nextEqualWeightClass_bound offset previous fields.val.weight).2
      have hbound : key.val < outerSeparateSteps D+1 := by
        change (nextEqualWeightClass offset previous fields.val.weight).val < _
        simp only [List.length_cons] at hcap
        omega
      let classID : Fin (outerSeparateSteps D+1) := ⟨key.val,hbound⟩
      let lower := Comp.emit .realCopy fields.val.weight
      let stored := Comp.emitN .arrayWrite 7 ((⟨B,fields.val⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) ×
        OuterInnerSource p index parts trees B), classID, lower.val)
      let previousCopy := Comp.emit .realCopy fields.val.weight
      let tail := enumerateTinyOuterInnerWithPrev B key.val (some previousCopy.val) rest (by
        change (nextEqualWeightClass offset previous fields.val.weight).val+rest.length ≤ _
        simp only [List.length_cons] at hcap
        omega)
      let event : OuterInnerEvent p index parts trees := {
        original := stored.val.1
        classID := stored.val.2.1
        lower := stored.val.2.2
        lower_pos := fields.val.positive
        lower_le := le_refl _
        upper_lt := by change fields.val.weight < 2*fields.val.weight;linarith [fields.val.positive] }
      let output := Comp.emit .arrayWrite (event::tail.val)
      exact {val:=output.val,trace:=fields.trace++key.trace++lower.trace++stored.trace++
        previousCopy.trace++tail.trace++output.trace}

noncomputable def enumerateTinyOuterInner (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) : Comp (List (OuterInnerEvent p index parts trees)) :=
  enumerateTinyOuterInnerWithPrev B offset none sources hcap

 theorem enumerateTinyOuterInnerWithPrev_originals (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val.map OuterInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      simp only [enumerateTinyOuterInnerWithPrev,Comp.emit_val,Comp.emitN_val,List.map_cons,ih]

 theorem enumerateTinyOuterInner_originals (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyOuterInner B offset sources hcap).val.map OuterInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) :=
  enumerateTinyOuterInnerWithPrev_originals B offset none sources hcap

 theorem enumerateTinyOuterInnerWithPrev_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyOuterInnerWithPrev B offset previous sources hcap).cost ≤ 18*sources.length := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      have hk := nextEqualWeightClass_cost offset previous source.weight
      unfold enumerateTinyOuterInnerWithPrev
      simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
        List.length_nil,List.length_replicate]
      change 4+(nextEqualWeightClass offset previous source.weight).cost+1+7+1+
        (enumerateTinyOuterInnerWithPrev B _ _ rest _).cost+1 ≤ _
      have ht := ih (nextEqualWeightClass offset previous source.weight).val (some source.weight) (by
        have hb := (nextEqualWeightClass_bound offset previous source.weight).2
        simp only [List.length_cons] at hcap
        omega)
      omega

 theorem enumerateTinyOuterInner_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyOuterInner B offset sources hcap).cost ≤ 18*sources.length :=
  enumerateTinyOuterInnerWithPrev_cost B offset none sources hcap

/-- The keys and heights are exactly those of the audited equality-aware
counter. This connects the executable enumeration to its order specification. -/
 theorem enumerateTinyOuterInnerWithPrev_keys
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D) :
    (enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val.map
      (fun event => (event.classID.val,event.lower)) =
        equalWeightClassSpec offset previous (sources.map OuterInnerSource.weight) := by
  induction sources generalizing offset previous with
  | nil => rfl
  | cons source rest ih =>
      simp only [enumerateTinyOuterInnerWithPrev,Comp.emit_val,Comp.emitN_val,List.map_cons,
        equalWeightClassSpec,ih]

 theorem enumerateTinyOuterInnerWithPrev_key_order
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (offset : ℕ) (previous : Option ℝ) (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length ≤ outerSeparateSteps D)
    (sorted : (sources.map OuterInnerSource.weight).Pairwise (· ≤ ·)) :
    ((enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val.map
      (fun event => (event.classID.val,event.lower))).Pairwise SameClassOrder := by
  rw [enumerateTinyOuterInnerWithPrev_keys]
  exact equalWeightClassSpec_pairwise offset previous _ sorted

noncomputable def classifyGridOuterInner (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (source : OuterInnerSource p index parts trees B) : Comp (OuterInnerEvent p index parts trees) := by
  let fields := Comp.emitN .arrayRead 4 source
  let input : WindowedJoinRecord grid.grid parts.size := {
    original := (fields.val.source, fields.val.target, fields.val.weight)
    lo := 0
    hi := grid.grid.len
    coverage := by
      have hw : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w source.edge := by
        rw [← source.weight_eq]; exact source.above
      obtain ⟨i, hl, hu⟩ := SeparateOuterBlockGrid.coverage grid hns source.edge hw
      rw [← source.weight_eq] at hl hu
      exact ⟨i, hl, hu, Nat.zero_le _, Nat.le_of_lt i.isLt⟩ }
  let classified := classifyWindowedJoinRecord grid.grid input
  let classRead := Comp.emit .arrayRead classified.val.val.classID
  let lower := Comp.emit .arrayRead classified.val.val.lower
  let classID : Fin (outerSeparateSteps D+1) := ⟨classRead.val.val, classRead.val.isLt.trans_le grid.size_le⟩
  let stored := Comp.emitN .arrayWrite 7 ((⟨B,fields.val⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) ×
    OuterInnerSource p index parts trees B), classID, lower.val)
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

noncomputable def classifyGridOuterInnerList (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B) :
    List (OuterInnerSource p index parts trees B) → Comp (List (OuterInnerEvent p index parts trees))
  | [] => Comp.pure []
  | source :: rest => Comp.bind (classifyGridOuterInner B hns grid source) fun head =>
      Comp.bind (classifyGridOuterInnerList B hns grid rest) fun tail => Comp.emit .arrayWrite (head :: tail)

structure OuterInnerBlockOrder (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (sources : List (OuterInnerSource p index parts trees B)) where
  events : List (OuterInnerEvent p index parts trees)
  originals_perm : (events.map OuterInnerEvent.original).Perm (sources.map (fun source => ⟨B,source⟩))

@[simp] theorem classifyGridOuterInner_original
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (source : OuterInnerSource p index parts trees B) :
    (classifyGridOuterInner B hns grid source).val.original = ⟨B,source⟩ := rfl

theorem classifyGridOuterInnerList_originals (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (sources : List (OuterInnerSource p index parts trees B)) :
    (classifyGridOuterInnerList B hns grid sources).val.map OuterInnerEvent.original =
      sources.map (fun source => ⟨B,source⟩) := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [classifyGridOuterInnerList, Comp.bind_val', Comp.emit_val, List.map_cons,
      classifyGridOuterInner_original, ih]

theorem classifyGridOuterInner_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (source : OuterInnerSource p index parts trees B) :
    (classifyGridOuterInner B hns grid source).cost ≤
      40+32*(Nat.clog 2 (outerSeparateSteps D+3)+1) := by
  have hlog := Nat.clog_mono_right 2 (show grid.grid.len+2 ≤ outerSeparateSteps D+3 by have := grid.size_le; omega)
  unfold classifyGridOuterInner
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN,
    List.length_cons, List.length_nil, List.length_replicate]
  have hc : ∀ input : WindowedJoinRecord grid.grid parts.size, input.lo = 0 → input.hi = grid.grid.len →
      (classifyWindowedJoinRecord grid.grid input).trace.length ≤
        27+32*(Nat.clog 2 (grid.grid.len+2)+1) := by
    intro input hl hu
    have hh := classifyWindowedJoinRecord_cost grid.grid input
    simpa only [hl, hu, Nat.sub_zero, Comp.cost] using hh
  calc
    _ ≤ 4+(27+32*(Nat.clog 2 (grid.grid.len+2)+1))+1+1+7 := by gcongr; exact hc _ rfl rfl
    _ ≤ _ := by omega

theorem classifyGridOuterInnerList_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (sources : List (OuterInnerSource p index parts trees B)) :
    (classifyGridOuterInnerList B hns grid sources).cost ≤
      (41+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have hc := classifyGridOuterInner_cost B hns grid source
    simp only [classifyGridOuterInnerList, Comp.bind_cost', Comp.emit_cost, List.length_cons]
    nlinarith

noncomputable def orderOuterInnerBlock (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B)) :
    Comp (OuterInnerBlockOrder B sources) := by
  let count := Comp.emit .arrayRead sources.length
  let test := Comp.emit .wordCmp (decide (count.val ≤ outerSeparateSteps D))
  let branch := Comp.emit .branch test.val
  let run : Comp (OuterInnerBlockOrder B sources) := if small : branch.val = true then by
      have hsmall : sources.length ≤ outerSeparateSteps D := of_decide_eq_true small
      let sorted := SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources
      have hp := SSSP.Routing.mergeSortComp_perm (fun source : OuterInnerSource p index parts trees B => source.weight) sources
      have hcap : 0+sorted.val.length ≤ outerSeparateSteps D := by rw [Nat.zero_add, hp.length_eq]; exact hsmall
      let numbered := enumerateTinyOuterInner B 0 sorted.val hcap
      exact {
        val := {
          events := numbered.val
          originals_perm := by
            rw [enumerateTinyOuterInner_originals]
            exact hp.map (fun source => (⟨B,source⟩ : (B : Fin (outerRadialParams D cert hmst).numBlocks) × OuterInnerSource p index parts trees B)) }
        trace := sorted.trace ++ numbered.trace }
    else by
      let grid := buildSeparateOuterBlockGrid p B hns
      let classified := classifyGridOuterInnerList B hns grid.val sources
      exact {
        val := {
          events := classified.val
          originals_perm := by rw [classifyGridOuterInnerList_originals] }
        trace := grid.trace ++ classified.trace }
  exact { val := run.val, trace := count.trace ++ test.trace ++ branch.trace ++ run.trace }

theorem orderOuterInnerBlock_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B)) :
    (orderOuterInnerBlock B hns sources).cost ≤
      3+(210+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*sources.length := by
  unfold orderOuterInnerBlock
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  split
  · rename_i hsmall
    have hs : sources.length ≤ outerSeparateSteps D := of_decide_eq_true hsmall
    have hc := SSSP.Routing.mergeSortComp_cost_le
      (fun source : OuterInnerSource p index parts trees B => source.weight) sources
    have hp := SSSP.Routing.mergeSortComp_perm
      (fun source : OuterInnerSource p index parts trees B => source.weight) sources
    have hl := Nat.clog_mono_right 2 (show sources.length+2 ≤ outerSeparateSteps D+3 by omega)
    have hmul := Nat.mul_le_mul_right sources.length hl
    simp only [List.length_append, traceLengthCost, Nat.zero_add]
    have hnumber := enumerateTinyOuterInner_cost B 0
      (SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources).val
      (by rw [Nat.zero_add,hp.length_eq];exact hs)
    have hnumber' := hnumber.trans_eq (congrArg (fun len : ℕ => 18*len) hp.length_eq)
    nlinarith
  · rename_i hlarge
    have hs : outerSeparateSteps D < sources.length := by
      have hh : ¬ sources.length ≤ outerSeparateSteps D := by intro h; exact hlarge (decide_eq_true h)
      omega
    have hg := buildSeparateOuterBlockGrid_cost p B hns
    have hc := classifyGridOuterInnerList_cost B hns (buildSeparateOuterBlockGrid p B hns).val sources
    simp only [List.length_append, traceLengthCost, Nat.zero_add]
    nlinarith

end SSSP.Outer
