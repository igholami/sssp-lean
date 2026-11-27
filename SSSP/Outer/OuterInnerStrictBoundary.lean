import SSSP.Outer.OuterInnerGroupedSemantics

/-! At retained inner merge heights, strict thresholds agree with original
weights inside their actual block. -/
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

theorem tinyOuterInner_lower_eq
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (offset : ℕ) (previous : Option ℝ)
    (sources : List (OuterInnerSource p index parts trees B))
    (hcap : offset+sources.length≤outerSeparateSteps D) :
    ∀e∈(enumerateTinyOuterInnerWithPrev B offset previous sources hcap).val,
      e.lower=e.original.2.weight := by
  induction sources generalizing offset previous with
  | nil => simp only [enumerateTinyOuterInnerWithPrev,Comp.pure_val,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons source rest ih =>
    simp only [enumerateTinyOuterInnerWithPrev,Comp.emit_val,Comp.emitN_val]
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    · exact ih _ _ _ e he

theorem orderOuterInnerBlock_strict_boundary
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (sources : List (OuterInnerSource p index parts trees B))
    (a b : OuterInnerEvent p index parts trees)
    (ha : a∈(orderOuterInnerBlock B hns sources).val.events)
    (hb : b∈(orderOuterInnerBlock B hns sources).val.events) :
    a.lower<b.lower ↔ a.original.2.weight<b.lower := by
  constructor
  · intro hw
    by_cases small : sources.length≤outerSeparateSteps D
    · let sorted := (SSSP.Routing.mergeSortComp (fun source : OuterInnerSource p index parts trees B => source.weight) sources).val
      have hlen : sorted.length=sources.length := (SSSP.Routing.mergeSortComp_perm _ _).length_eq
      have hcap : 0+sorted.length≤outerSeparateSteps D := by omega
      unfold orderOuterInnerBlock at ha
      simp only [Comp.emit_val,small,decide_true,↓reduceDIte] at ha
      change a∈(enumerateTinyOuterInnerWithPrev B 0 none sorted hcap).val at ha
      rw [tinyOuterInner_lower_eq B 0 none sorted hcap a ha] at hw
      exact hw
    · let grid := (buildSeparateOuterBlockGrid p B hns).val
      unfold orderOuterInnerBlock at ha hb
      simp only [Comp.emit_val,small,decide_false,Bool.false_eq_true,↓reduceDIte] at ha hb
      change a∈(classifyGridOuterInnerList B hns grid sources).val at ha
      change b∈(classifyGridOuterInnerList B hns grid sources).val at hb
      rw [classifyGridOuterInnerList_val] at ha hb
      obtain ⟨sa,hsa,rfl⟩ := List.mem_map.mp ha
      obtain ⟨sb,hsb,rfl⟩ := List.mem_map.mp hb
      obtain ⟨i,hi,hli⟩ := gridOuterInner_key_lower B hns grid sa
      obtain ⟨j,hj,hlj⟩ := gridOuterInner_key_lower B hns grid sb
      have hij : i.val<j.val := by
        by_contra hn
        have hle : j.val ≤ i.val := by omega
        by_cases he : i=j
        · rw [hli,hlj,he] at hw
          exact (lt_irrefl _) hw
        · have hne : i.val≠j.val := fun h => he (Fin.ext h)
          have hji : j.val < i.val := by omega
          have hgap := grid.grid.base_strictMono hji
          rw [hli,hlj] at hw
          linarith [grid.grid.base_pos j]
      have hgap := grid.grid.base_strictMono hij
      have hu := (classifyGridOuterInner B hns grid sa).val.upper_lt
      rw [hli] at hu
      rw [hlj]
      exact hu.trans_le hgap
  · intro hw
    exact a.lower_le.trans_lt hw

theorem buildOuterInnerBlock_strict_boundary
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (a b : OuterInnerEvent p index parts trees)
    (ha : a∈(buildOuterInnerBlock p index parts trees B).val)
    (hb : b∈(buildOuterInnerBlock p index parts trees B).val) :
    a.lower<b.lower ↔ a.original.2.weight<b.lower := by
  unfold buildOuterInnerBlock at ha hb
  simp only [Comp.emit_val] at ha hb
  split at ha
  · rename_i take
    have hns : 2≤blockSize (outerRadialParams D cert hmst) B :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp take).2
    have hal : p.inputs.aligned B=false := by
      have h := (Bool.and_eq_true_iff.mp take).1
      cases hf : p.inputs.aligned B <;> simp_all
    let sources := readOuterInnerSources p index parts trees B hal hns (trees B).selected (fun _ h => h)
    simp only [take,↓reduceDIte,Comp.bind_val',Comp.map_val] at hb
    change a∈(orderOuterInnerBlock B hns sources.val).val.events at ha
    change b∈(orderOuterInnerBlock B hns sources.val).val.events at hb
    exact orderOuterInnerBlock_strict_boundary B hns sources.val a b ha hb
  · simp at ha

theorem OuterInnerStream.strict_boundary
    (terminals : OuterGlobalTerminals p index parts)
    (stream : OuterInnerStream p index parts terminals.trees)
    (a b : OuterInnerEvent p index parts terminals.trees)
    (ha : a∈stream.events) (hb : b∈stream.events)
    (same : a.original.1=b.original.1) :
    a.lower<b.lower ↔ a.original.2.weight<b.lower := by
  have ha' := OuterInnerStream.member_cache terminals stream a ha
  have hb' := OuterInnerStream.member_cache terminals stream b hb
  rw [←same] at hb'
  rw [stream.cache_eq] at ha' hb'
  exact buildOuterInnerBlock_strict_boundary a.original.1 a b ha' hb'

end SSSP.Outer
