import SSSP.Outer.OuterGlobalTerminals
import SSSP.Outer.OuterBlockGrids

/-! Significant unaligned-block MST records, with actual computed part IDs.
Only source records produced by the selected-edge scan enter local ordering. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] outerSeparateSteps

private theorem traceLengthCost {α : Type} (run : Comp α) : run.trace.length = run.cost := rfl
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (trees : OuterBlockSelections D cert hmst)

theorem outerSelectedBelow_part_eq (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e ∈ (trees B).selected)
    (hw : (blockMultigraph (outerRadialParams D cert hmst) B).w e < p.inputs.cutoff B) :
    outerBlockPart p index parts B ((blockMultigraph _ B).u e) =
      outerBlockPart p index parts B ((blockMultigraph _ B).v e) := by
  have hcanonical : e ∈ (blockMST (outerRadialParams D cert hmst) B).edges := by
    rw [← List.mem_toFinset, (trees B).selected_spec, (trees B).tree_eq] at he
    exact he
  apply (parts.same_iff _ _).mpr
  apply outerPartMSTStep_same D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs)
  refine ⟨B,(blockStateEquiv _ B ((blockMultigraph _ B).u e)).val,
    (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val,_,hns,?_,?_,?_,?_,hw⟩
  · simp only [Equiv.symm_apply_apply]
  · simp only [Equiv.symm_apply_apply]
  · exact (blockStateEquiv _ B ((blockMultigraph _ B).u e)).property
  · exact ⟨B,e,hcanonical,rfl,Or.inl ⟨rfl,rfl⟩⟩

structure OuterInnerSource (B : Fin (outerRadialParams D cert hmst).numBlocks) where
  edge : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m
  source : Fin parts.size
  target : Fin parts.size
  weight : ℝ
  selected : edge ∈ (trees B).selected
  unaligned : p.inputs.aligned B = false
  source_eq : source = outerBlockPart p index parts B ((blockMultigraph _ B).u edge)
  target_eq : target = outerBlockPart p index parts B ((blockMultigraph _ B).v edge)
  weight_eq : weight = (blockMultigraph (outerRadialParams D cert hmst) B).w edge
  above : p.inputs.cutoff B ≤ weight
  positive : 0 < weight

noncomputable def readOuterInnerSources (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) :
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) →
      (∀ e ∈ edges, e ∈ (trees B).selected) → Comp (List (OuterInnerSource p index parts trees B))
  | [], _ => Comp.pure []
  | e :: rest, he => by
    let H := blockMultigraph (outerRadialParams D cert hmst) B
    let weight := Comp.emit .arrayRead (H.w e)
    let cutoff := Comp.emit .arrayRead (p.inputs.cutoff B)
    let keep := Comp.realLe cutoff.val weight.val
    let branch := Comp.emit .branch keep.val
    let head : Comp (Option (OuterInnerSource p index parts trees B)) :=
      if take : branch.val = true then by
        have hw : p.inputs.cutoff B ≤ H.w e := of_decide_eq_true take
        let u := Comp.emit .arrayRead (H.u e)
        let v := Comp.emit .arrayRead (H.v e)
        let su := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B u.val).val))
        let sv := Comp.emit .arrayRead (index (.ord (blockStateEquiv _ B v.val).val))
        let pu := Comp.emit .arrayRead (parts.part su.val)
        let pv := Comp.emit .arrayRead (parts.part sv.val)
        let stored := Comp.emitN .arrayWrite 4 (e, pu.val, pv.val, weight.val)
        exact {
          val := some {
            edge := stored.val.1
            source := stored.val.2.1
            target := stored.val.2.2.1
            weight := stored.val.2.2.2
            selected := he e List.mem_cons_self
            unaligned := hal
            source_eq := rfl
            target_eq := rfl
            weight_eq := rfl
            above := hw
            positive := (outerStoredCutoff_pos p B hns).trans_le hw }
          trace := u.trace ++ v.trace ++ su.trace ++ sv.trace ++ pu.trace ++ pv.trace ++ stored.trace }
      else Comp.pure none
    let tail := readOuterInnerSources B hal hns rest (fun f hf => he f (List.mem_cons_of_mem _ hf))
    let output := match head.val with
      | none => Comp.pure tail.val
      | some record => Comp.emit .arrayWrite (record :: tail.val)
    exact { val := output.val, trace := weight.trace ++ cutoff.trace ++ keep.trace ++ branch.trace ++
      head.trace ++ tail.trace ++ output.trace }

structure OuterInnerEvent where
  original : (B : Fin (outerRadialParams D cert hmst).numBlocks) × OuterInnerSource p index parts trees B
  classID : Fin (outerSeparateSteps D+1)
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : lower ≤ original.2.weight
  upper_lt : original.2.weight < 2*lower

theorem readOuterInnerSources_length (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m))
    (he : ∀ e ∈ edges, e ∈ (trees B).selected) :
    (readOuterInnerSources p index parts trees B hal hns edges he).val.length ≤ edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have ht := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
    unfold readOuterInnerSources
    simp only [Comp.emit_val, Comp.emitN_val]
    split <;> simp only [Comp.emit_val, Comp.emitN_val, Comp.pure_val, List.length_cons]
    all_goals omega

theorem readOuterInnerSources_edgeIDs (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m))
    (he : ∀ e ∈ edges, e ∈ (trees B).selected) :
    (readOuterInnerSources p index parts trees B hal hns edges he).val.map OuterInnerSource.edge =
      edges.filter (fun e => decide (p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    unfold readOuterInnerSources
    simp only [Comp.emit_val, Comp.emitN_val, Comp.realLe]
    by_cases hw : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e <;>
      simp only [hw, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        dite_true, dite_false, Comp.emit_val, Comp.emitN_val, Comp.pure_val,
        List.map_cons, ih, List.filter_cons]

theorem readOuterInnerSources_cost (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : p.inputs.aligned B = false)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m))
    (he : ∀ e ∈ edges, e ∈ (trees B).selected) :
    (readOuterInnerSources p index parts trees B hal hns edges he).cost ≤ 15*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have ht := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
    unfold readOuterInnerSources
    simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN, Comp.realLe,
      List.length_cons, List.length_nil, List.length_replicate]
    split
    · simp only [List.length_append, Comp.emit, Comp.emitN, List.length_replicate,
        List.length_cons, List.length_nil, traceLengthCost]
      change (readOuterInnerSources p index parts trees B hal hns rest _).cost ≤ _ at ht
      omega
    · simp only [Comp.pure, List.length_append, List.length_nil, Nat.add_zero,
        Comp.emit, Comp.emitN, List.length_replicate, List.length_cons, traceLengthCost]
      omega

def OuterInnerEvent.rounded (event : OuterInnerEvent p index parts trees) : WeightedMergeRecord parts.size :=
  (event.original.2.source, event.original.2.target, event.lower)

theorem OuterInnerEvent.preserves_terminal
    (terminals : OuterGlobalTerminals p index parts)
    (event : OuterInnerEvent p index parts terminals.trees) :
    terminals.partition.part event.original.2.source = terminals.partition.part event.original.2.target := by
  rw [event.original.2.source_eq, event.original.2.target_eq]
  exact terminals.unaligned_edge event.original.1 event.original.2.unaligned
    event.original.2.edge event.original.2.selected

end SSSP.Outer
