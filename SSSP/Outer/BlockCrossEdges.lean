import SSSP.Outer.MacroFreeWeightedReverse
import SSSP.Primitives.BucketConstruction

/-! One-pass construction of weighted cross-block arc buckets. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

abbrev CrossState := Fin (Fintype.card (AugState D cert hmst))
abbrev CrossPayload := CrossState D cert hmst × CrossState D cert hmst × ℝ
abbrev CrossRecord := Fin (augNumBlocks D cert hmst) × CrossPayload D cert hmst

noncomputable def crossRecord (reverse : Bool) (r : OuterArcRecord D cert hmst) : CrossRecord D cert hmst :=
  if reverse then
    (augBlockOf D cert hmst r.2.1,
      outerStateEquiv D cert hmst r.2.1, outerStateEquiv D cert hmst r.1, augArcLen D cert hmst r.2.2)
  else
    (augBlockOf D cert hmst r.1,
      outerStateEquiv D cert hmst r.1, outerStateEquiv D cert hmst r.2.1, augArcLen D cert hmst r.2.2)

noncomputable def buildCrossRecords (reverse : Bool) :
    List (OuterArcRecord D cert hmst) → Comp (List (CrossRecord D cert hmst))
  | [] => Comp.pure []
  | r :: rs => Comp.bind (buildCrossRecords reverse rs) fun tail =>
      let source := if reverse then r.2.1 else r.1
      let target := if reverse then r.1 else r.2.1
      Comp.bind (Comp.emit .arrayRead (augBlockOf D cert hmst source)) fun B =>
        Comp.bind (Comp.emit .arrayRead (outerStateEquiv D cert hmst source)) fun x =>
          Comp.bind (Comp.emit .arrayRead (outerStateEquiv D cert hmst target)) fun y =>
            Comp.bind (Comp.emit .realCopy (augArcLen D cert hmst r.2.2)) fun w =>
              Comp.emit .arrayWrite ((B,x,y,w) :: tail)

@[simp] theorem buildCrossRecords_val (reverse : Bool) (rs : List (OuterArcRecord D cert hmst)) :
    (buildCrossRecords D cert hmst reverse rs).val = rs.map (crossRecord D cert hmst reverse) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [buildCrossRecords, Comp.bind_val', Comp.emit_val, ih, List.map_cons]
    cases reverse <;> rfl

@[simp] theorem buildCrossRecords_cost (reverse : Bool) (rs : List (OuterArcRecord D cert hmst)) :
    (buildCrossRecords D cert hmst reverse rs).cost = 5 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [buildCrossRecords, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
    omega

noncomputable def buildBlockCrossEdges (reverse : Bool := false) :
    Comp (Fin (augNumBlocks D cert hmst) → List (CrossPayload D cert hmst)) :=
  Comp.bind (filterQuotientArcs D cert hmst (outerArcList D cert hmst)) fun arcs =>
    Comp.bind (buildCrossRecords D cert hmst reverse arcs) fun records =>
      buildBuckets Prod.fst Prod.snd records

noncomputable abbrev blockCrossEdges (reverse : Bool := false) := (buildBlockCrossEdges D cert hmst reverse).val

theorem blockCrossEdges_records (reverse : Bool) (B : Fin (augNumBlocks D cert hmst))
    (payload : CrossPayload D cert hmst) :
    payload ∈ blockCrossEdges D cert hmst reverse B ↔
      ∃ r ∈ (outerArcList D cert hmst).filter (isQuotientArc D cert hmst),
        (crossRecord D cert hmst reverse r).1 = B ∧
        (crossRecord D cert hmst reverse r).2 = payload := by
  change payload ∈ (buildBuckets Prod.fst Prod.snd
    (buildCrossRecords D cert hmst reverse
      (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val).val).val B ↔ _
  rw [buildBuckets_mem, buildCrossRecords_val, filterQuotientArcs_val]
  constructor
  · rintro ⟨record,hm,hB,hp⟩
    obtain ⟨r,hr,heq⟩ := List.mem_map.mp hm
    subst record
    exact ⟨r,hr,hB,hp⟩
  · rintro ⟨r,hr,hB,hp⟩
    exact ⟨crossRecord D cert hmst reverse r,List.mem_map.mpr ⟨r,hr,rfl⟩,hB,hp⟩

theorem blockCrossEdges_forward_mem (B : Fin (augNumBlocks D cert hmst))
    (x y : AugState D cert hmst) (w : ℝ) :
    (outerStateEquiv D cert hmst x,outerStateEquiv D cert hmst y,w) ∈ blockCrossEdges D cert hmst false B ↔
      augBlockOf D cert hmst x = B ∧ augBlockOf D cert hmst y ≠ B ∧
      (outerStateEquiv D cert hmst y,w) ∈ (macroFreeWeightedGraph D cert hmst).adj (outerStateEquiv D cert hmst x) := by
  rw [blockCrossEdges_records, macroFreeWeightedGraph_mem]
  constructor
  · rintro ⟨⟨a,z,k⟩,hr,hB,hpayload⟩
    change (outerStateEquiv D cert hmst a,outerStateEquiv D cert hmst z,augArcLen D cert hmst k) =
      (outerStateEquiv D cert hmst x,outerStateEquiv D cert hmst y,w) at hpayload
    simp only [Prod.mk.injEq] at hpayload
    obtain ⟨ha,hz,hw⟩ := hpayload
    have hax := (outerStateEquiv D cert hmst).injective ha
    have hzy := (outerStateEquiv D cert hmst).injective hz
    subst a; subst z
    obtain ⟨hm,hq⟩ := List.mem_filter.mp hr
    have hq' : k.isMacro = false ∧ augBlockOf D cert hmst x ≠ augBlockOf D cert hmst y := by
      simpa only [isQuotientArc, decide_eq_true_eq] using hq
    change augBlockOf D cert hmst x = B at hB
    refine ⟨hB,?_,k,(mem_outerArcList_iff D cert hmst x y k).mp hm,hq'.1,hw.symm⟩
    intro hy
    exact hq'.2 (hB.trans hy.symm)
  · rintro ⟨hx,hy,k,ha,hk,hw⟩
    refine ⟨(x,y,k),List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst x y k).mpr ha,?_⟩,hx,?_⟩
    · simp only [isQuotientArc, decide_eq_true_eq]
      refine ⟨hk,?_⟩
      intro h
      exact hy (h.symm.trans hx)
    · change (_,_,augArcLen D cert hmst k) = (_,_,w)
      rw [hw]

theorem blockCrossEdges_reverse_mem (B : Fin (augNumBlocks D cert hmst))
    (x y : AugState D cert hmst) (w : ℝ) :
    (outerStateEquiv D cert hmst x,outerStateEquiv D cert hmst y,w) ∈ blockCrossEdges D cert hmst true B ↔
      augBlockOf D cert hmst x = B ∧ augBlockOf D cert hmst y ≠ B ∧
      (outerStateEquiv D cert hmst y,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj (outerStateEquiv D cert hmst x) := by
  rw [blockCrossEdges_records, reverseMacroFreeWeightedGraph_mem]
  constructor
  · rintro ⟨⟨a,z,k⟩,hr,hB,hpayload⟩
    change (outerStateEquiv D cert hmst z,outerStateEquiv D cert hmst a,augArcLen D cert hmst k) =
      (outerStateEquiv D cert hmst x,outerStateEquiv D cert hmst y,w) at hpayload
    simp only [Prod.mk.injEq] at hpayload
    obtain ⟨hz,ha,hw⟩ := hpayload
    have hzx := (outerStateEquiv D cert hmst).injective hz
    have hay := (outerStateEquiv D cert hmst).injective ha
    subst z; subst a
    obtain ⟨hm,hq⟩ := List.mem_filter.mp hr
    have hq' : k.isMacro = false ∧ augBlockOf D cert hmst y ≠ augBlockOf D cert hmst x := by
      simpa only [isQuotientArc, decide_eq_true_eq] using hq
    change augBlockOf D cert hmst x = B at hB
    refine ⟨hB,?_,k,(mem_outerArcList_iff D cert hmst y x k).mp hm,hq'.1,hw.symm⟩
    intro hy
    exact hq'.2 (hy.trans hB.symm)
  · rintro ⟨hx,hy,k,ha,hk,hw⟩
    refine ⟨(y,x,k),List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst y x k).mpr ha,?_⟩,hx,?_⟩
    · simp only [isQuotientArc, decide_eq_true_eq]
      refine ⟨hk,?_⟩
      intro h
      exact hy (h.trans hx)
    · change (_,_,augArcLen D cert hmst k) = (_,_,w)
      rw [hw]

theorem blockCrossEdges_size (reverse : Bool) :
    (∑ B : Fin (augNumBlocks D cert hmst), (blockCrossEdges D cert hmst reverse B).length) ≤
      (outerArcList D cert hmst).length := by
  change (∑ B, ((buildBuckets Prod.fst Prod.snd
    (buildCrossRecords D cert hmst reverse
      (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val).val).val B).length) ≤ _
  simp_rw [buildBuckets_val]
  rw [bucket_sum_length, buildCrossRecords_val, List.length_map, filterQuotientArcs_val]
  exact List.length_filter_le _ _

theorem buildBlockCrossEdges_cost (reverse : Bool) :
    (buildBlockCrossEdges D cert hmst reverse).cost ≤ 200 * (G.m + G.n) := by
  have hf := filterQuotientArcs_cost D cert hmst (outerArcList D cert hmst)
  have hl : (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val.length ≤
      (outerArcList D cert hmst).length := by
    rw [filterQuotientArcs_val]
    exact List.length_filter_le _ _
  have ha := outerArcList_length_le D cert hmst
  have hn := augNumBlocks_le D cert hmst
  unfold buildBlockCrossEdges
  simp only [Comp.bind_cost', buildCrossRecords_cost, buildBuckets_cost, buildCrossRecords_val, List.length_map]
  omega

end SSSP.Outer
