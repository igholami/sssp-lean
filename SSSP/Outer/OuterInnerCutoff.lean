import SSSP.Outer.OuterInnerGroupedSemantics

/-! Actual separately generated heights never fall below their block cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {trees : OuterBlockSelections D cert hmst}

theorem buildSeparateOuterBlockGrid_base_ge
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (i : Fin (buildSeparateOuterBlockGrid p B hns).val.grid.len) :
    p.inputs.cutoff B≤(buildSeparateOuterBlockGrid p B hns).val.grid.base i := by
  let points := doublingPoints (outerSeparateSteps D+1) (p.inputs.cutoff B)
    (Comp.doubleReal (outerSeparateSteps D) (p.inputs.cutoff B)).val
  have hi : i.val < points.val.length := by
    have bound := i.isLt
    change i.val < (copyScalarList .real 0 points.val).val.size at bound
    have copied := copyScalarList_toList .real 0 points.val
    have size := congrArg List.length copied
    simp only [Array.length_toList] at size
    omega
  change p.inputs.cutoff B ≤ (copyScalarList .real 0 points.val).val[i.val]
  have copied := copyScalarList_toList .real 0 points.val
  have entry : (copyScalarList .real 0 points.val).val[i.val] = points.val[i.val] := by
    have h : (copyScalarList .real 0 points.val).val.toList[i.val] = points.val[i.val] := by
      simp only [copied]
    simpa only [Array.getElem_toList] using h
  rw [entry]
  exact (doublingPoints_bounds _ _ _ (outerStoredCutoff_pos p B hns) _ (List.getElem_mem hi)).2.1

theorem tinyOuterInner_lower_ge
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (offset : ℕ) (previous : Option ℝ)
    (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length≤outerSeparateSteps D) :
    ∀e∈(enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val,
      p.inputs.cutoff B≤e.lower := by
  induction sources generalizing offset previous with
  | nil => simp only [enumerateTinyOuterInnerWithPrev,Comp.pure_val,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons source rest ih =>
    simp only [enumerateTinyOuterInnerWithPrev,Comp.emit_val,Comp.emitN_val]
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact source.above
    · exact ih _ _ _ e he

theorem orderOuterInnerBlock_lower_ge
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B))
    (e : OuterInnerEvent p index parts trees)
    (he : e∈(orderOuterInnerBlock B hns sources).val.events) : p.inputs.cutoff B≤e.lower := by
  by_cases small : sources.length≤outerSeparateSteps D
  · let sorted := (SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources).val
    have hlen : sorted.length=sources.length := (SSSP.Routing.mergeSortComp_perm _ _).length_eq
    have hcap : 0+sorted.length≤outerSeparateSteps D := by omega
    unfold orderOuterInnerBlock at he
    simp only [Comp.emit_val,small,decide_true,↓reduceDIte] at he
    change e∈(enumerateTinyOuterInnerWithPrev B 0 none sorted hcap).val at he
    exact tinyOuterInner_lower_ge B 0 none sorted hcap e he
  · let grid := (buildSeparateOuterBlockGrid p B hns).val
    unfold orderOuterInnerBlock at he
    simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at he
    change e∈(classifyGridOuterInnerList B hns grid sources).val at he
    rw [classifyGridOuterInnerList_val] at he
    obtain ⟨source,hs,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,hl⟩ := gridOuterInner_key_lower B hns grid source
    rw [hl]
    exact buildSeparateOuterBlockGrid_base_ge B hns i

theorem buildOuterInnerBlock_lower_ge
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : OuterInnerEvent p index parts trees)
    (he : e∈(buildOuterInnerBlock p index parts trees B).val) : p.inputs.cutoff B≤e.lower := by
  unfold buildOuterInnerBlock at he
  simp only [Comp.emit_val] at he
  split at he
  · rename_i take
    have hns : 2≤blockSize (outerRadialParams D cert hmst) B :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : p.inputs.aligned B=false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases hf : p.inputs.aligned B <;> simp_all
    let sources := readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)
    change e∈(orderOuterInnerBlock B hns sources.val).val.events at he
    exact orderOuterInnerBlock_lower_ge B hns sources.val e he
  · simp at he

theorem OuterInnerStream.lower_ge_cutoff
    (terminals : OuterGlobalTerminals p index parts)
    (stream : OuterInnerStream p index parts terminals.trees)
    (e : OuterInnerEvent p index parts terminals.trees) (he : e∈stream.events) :
    p.inputs.cutoff e.original.1≤e.lower := by
  have hm := OuterInnerStream.member_cache terminals stream e he
  rw [stream.cache_eq] at hm
  exact buildOuterInnerBlock_lower_ge e.original.1 e hm

end SSSP.Outer
