import SSSP.Outer.OuterInnerStrictBoundary

/-! Actual inner weak boundaries use an exact closed weight cutoff for tiny
streams, or the next strict doubling boundary for gridded streams. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {trees : OuterBlockSelections D cert hmst}

theorem gridOuterInner_weak_boundary
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (grid : SeparateOuterBlockGrid p B)
    (a b : OuterInnerSource p index parts trees B) :
    (classifyGridOuterInner B hns grid a).val.lower≤(classifyGridOuterInner B hns grid b).val.lower ↔
      a.weight<2*(classifyGridOuterInner B hns grid b).val.lower := by
  obtain ⟨i,hi,hli⟩ := gridOuterInner_key_lower B hns grid a
  obtain ⟨j,hj,hlj⟩ := gridOuterInner_key_lower B hns grid b
  constructor
  · intro h
    have hu := (classifyGridOuterInner B hns grid a).val.upper_lt
    change a.weight<2*(classifyGridOuterInner B hns grid a).val.lower at hu
    linarith
  · intro h
    by_contra hn
    have hij : j.val < i.val := by
      by_contra hji
      have hle : i.val≤j.val := by omega
      by_cases he : i=j
      · rw [hli,hlj,he] at hn
        exact hn le_rfl
      · have hne : i.val≠j.val := fun h => he (Fin.ext h)
        have hij : i.val<j.val := by omega
        have hgap := grid.grid.base_strictMono hij
        rw [hli,hlj] at hn
        have hp := grid.grid.base_pos i
        linarith
    have hgap := grid.grid.base_strictMono hij
    have hl := (classifyGridOuterInner B hns grid a).val.lower_le
    change (classifyGridOuterInner B hns grid a).val.lower≤a.weight at hl
    rw [hli] at hl
    rw [hlj] at h
    linarith

theorem orderOuterInnerBlock_weak_predicate
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B))
    (boundary : OuterInnerEvent p index parts trees)
    (hb : boundary∈(orderOuterInnerBlock B hns sources).val.events) :
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧
      (∀w,P w → w<2*boundary.lower) ∧
      (∀w,w≤boundary.lower → P w) ∧
      ∀e∈(orderOuterInnerBlock B hns sources).val.events,
        (e.lower≤boundary.lower ↔ P e.original.2.weight) := by
  by_cases small : sources.length≤outerSeparateSteps D
  · let sorted := (SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources).val
    have hlen : sorted.length=sources.length := (SSSP.Routing.mergeSortComp_perm _ _).length_eq
    have hcap : 0+sorted.length≤outerSeparateSteps D := by omega
    refine ⟨(fun w => w≤boundary.lower),boundary.lower_pos.le,?_,?_,(fun _ h => h),?_⟩
    · intro a c hac hc
      exact hac.trans hc
    · intro w hw
      linarith [boundary.lower_pos]
    · intro e he
      unfold orderOuterInnerBlock at he
      simp only [Comp.emit_val,small,decide_true,↓reduceDIte] at he
      change e∈(enumerateTinyOuterInnerWithPrev B 0 none sorted hcap).val at he
      rw [tinyOuterInner_lower_eq B 0 none sorted hcap e he]
  · let grid := (buildSeparateOuterBlockGrid p B hns).val
    have hb' := hb
    unfold orderOuterInnerBlock at hb'
    simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at hb'
    change boundary∈(classifyGridOuterInnerList B hns grid sources).val at hb'
    rw [classifyGridOuterInnerList_val] at hb'
    obtain ⟨b,hbsource,hboundary⟩ := List.mem_map.mp hb'
    refine ⟨(fun w => w<2*boundary.lower),by linarith [boundary.lower_pos],?_,
      (fun _ h => h),?_,?_⟩
    · intro a c hac hc
      exact hac.trans_lt hc
    · intro w hw
      linarith [boundary.lower_pos]
    · intro e he
      unfold orderOuterInnerBlock at he
      simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at he
      change e∈(classifyGridOuterInnerList B hns grid sources).val at he
      rw [classifyGridOuterInnerList_val] at he
      obtain ⟨a,hasource,rfl⟩ := List.mem_map.mp he
      rw [←hboundary]
      simpa only [classifyGridOuterInner_original] using gridOuterInner_weak_boundary B hns grid a b

theorem buildOuterInnerBlock_weak_predicate
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (boundary : OuterInnerEvent p index parts trees)
    (hb : boundary∈(buildOuterInnerBlock p index parts trees B).val) :
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧
      (∀w,P w → w<2*boundary.lower) ∧ (∀w,w≤boundary.lower → P w) ∧
      ∀e∈(buildOuterInnerBlock p index parts trees B).val,
        (e.lower≤boundary.lower ↔ P e.original.2.weight) := by
  unfold buildOuterInnerBlock at hb ⊢
  simp only [Comp.emit_val] at hb ⊢
  split at hb
  · rename_i take
    have hns : 2≤blockSize (outerRadialParams D cert hmst) B :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : p.inputs.aligned B=false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases hf : p.inputs.aligned B <;> simp_all
    let sources := readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)
    simp only [take,↓reduceDIte,Comp.bind_val',Comp.map_val]
    change boundary∈(orderOuterInnerBlock B hns sources.val).val.events at hb
    exact orderOuterInnerBlock_weak_predicate B hns sources.val boundary hb
  · simp at hb

theorem OuterInnerStream.weak_predicate
    (terminals : OuterGlobalTerminals p index parts)
    (stream : OuterInnerStream p index parts terminals.trees)
    (boundary : OuterInnerEvent p index parts terminals.trees) (hb : boundary∈stream.events) :
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧
      (∀w,P w → w<2*boundary.lower) ∧ (∀w,w≤boundary.lower → P w) ∧
      ∀e∈stream.events,e.original.1=boundary.original.1 →
        (e.lower≤boundary.lower ↔ P e.original.2.weight) := by
  have hb' := OuterInnerStream.member_cache terminals stream boundary hb
  rw [stream.cache_eq] at hb'
  obtain ⟨P,hzero,hdown,hbound,hcontains,hP⟩ := buildOuterInnerBlock_weak_predicate boundary.original.1 boundary hb'
  refine ⟨P,hzero,hdown,hbound,hcontains,?_⟩
  intro e he hsame
  have he' := OuterInnerStream.member_cache terminals stream e he
  rw [hsame,stream.cache_eq] at he'
  exact hP e he'

end SSSP.Outer
