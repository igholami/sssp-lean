import SSSP.Outer.QuotientConstruction
import SSSP.Outer.BottleneckPropagation
import SSSP.Primitives.WeightedAdjacency

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def filterMacroFreeArcs : List (OuterArcRecord D cert hmst) → Comp (List (OuterArcRecord D cert hmst))
  | [] => Comp.pure []
  | r :: rest =>
    Comp.bind (Comp.emit .arrayRead r.2.2.isMacro) fun ism =>
      if ism then filterMacroFreeArcs rest else
        Comp.bind (filterMacroFreeArcs rest) fun tail => Comp.emit .arrayWrite (r :: tail)

theorem filterMacroFreeArcs_val (rs : List (OuterArcRecord D cert hmst)) :
    (filterMacroFreeArcs D cert hmst rs).val = rs.filter (fun r => !r.2.2.isMacro) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [filterMacroFreeArcs, Comp.bind_val', Comp.emit_val]
    cases hr : r.2.2.isMacro <;> simp [hr, ih, Comp.bind_val', Comp.emit_val]

theorem filterMacroFreeArcs_cost (rs : List (OuterArcRecord D cert hmst)) :
    (filterMacroFreeArcs D cert hmst rs).cost ≤ 2 * rs.length := by
  induction rs with
  | nil => simp [filterMacroFreeArcs, Comp.pure_cost]
  | cons r rest ih =>
    simp only [filterMacroFreeArcs, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    cases r.2.2.isMacro <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.pure_cost] <;> omega

noncomputable def buildMacroFreeWeightedGraph : Comp WeightedDigraph :=
  Comp.bind (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)) fun arcs =>
    buildWeightedGraph (fun r => outerStateEquiv D cert hmst r.1)
      (fun r => outerStateEquiv D cert hmst r.2.1)
      (fun r => augArcLen D cert hmst r.2.2) arcs (fun r _ => augArcLen_nonneg D cert hmst r.2.2)

noncomputable abbrev macroFreeWeightedGraph : WeightedDigraph := (buildMacroFreeWeightedGraph D cert hmst).val

theorem macroFreeWeightedGraph_mem (x y : AugState D cert hmst) (w : ℝ) :
    (outerStateEquiv D cert hmst y,w) ∈ (macroFreeWeightedGraph D cert hmst).adj (outerStateEquiv D cert hmst x) ↔
      ∃ k, AugHasArc D cert hmst x y k ∧ k.isMacro = false ∧ w = augArcLen D cert hmst k := by
  change (outerStateEquiv D cert hmst y,w) ∈
    (buildWeightedGraph (fun r : OuterArcRecord D cert hmst => outerStateEquiv D cert hmst r.1)
      (fun r => outerStateEquiv D cert hmst r.2.1) (fun r => augArcLen D cert hmst r.2.2)
      (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)).val
      (fun r _ => augArcLen_nonneg D cert hmst r.2.2)).val.adj _ ↔ _
  rw [buildWeightedGraph_mem, filterMacroFreeArcs_val]
  constructor
  · rintro ⟨⟨a,b,k⟩, hr, ha, hb, hw⟩
    have hax := (outerStateEquiv D cert hmst).injective ha
    have hby := (outerStateEquiv D cert hmst).injective hb
    dsimp only at hax hby hw hr
    subst a; subst b
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hr
    exact ⟨k,(mem_outerArcList_iff D cert hmst x y k).mp hm, by simpa using hk, hw.symm⟩
  · rintro ⟨k,hm,hk,hw⟩
    exact ⟨(x,y,k), List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst x y k).mpr hm,
      by simp [hk]⟩, rfl, rfl, hw.symm⟩

theorem buildMacroFreeWeightedGraph_cost :
    (buildMacroFreeWeightedGraph D cert hmst).cost ≤ 90 * (G.m + G.n) := by
  have hf := filterMacroFreeArcs_cost D cert hmst (outerArcList D cert hmst)
  have hl : (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)).val.length ≤
      (outerArcList D cert hmst).length := by
    rw [filterMacroFreeArcs_val]; exact List.length_filter_le _ _
  have ha := outerArcList_length_le D cert hmst
  have hn := card_augState_le D cert hmst
  unfold buildMacroFreeWeightedGraph
  rw [Comp.bind_cost', buildWeightedGraph_cost]
  omega

theorem augMacroFreeWalk_lift {x y : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (hp : p.isMacroFree) :
    ∃ q : (macroFreeWeightedGraph D cert hmst).Walk
        (outerStateEquiv D cert hmst x) (outerStateEquiv D cert hmst y),
      ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction p with
  | nil x =>
    refine ⟨WeightedDigraph.Walk.nil (G := macroFreeWeightedGraph D cert hmst) _, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons x mid y k hk rest ih =>
    obtain ⟨q,hq⟩ := ih hp.2
    refine ⟨WeightedDigraph.Walk.cons (G := macroFreeWeightedGraph D cert hmst) (augArcLen D cert hmst k)
      ((macroFreeWeightedGraph_mem D cert hmst x mid _).mpr ⟨k,hk,hp.1,rfl⟩) q, ?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hq _ (ha.trans (le_max_left _ _))]
    simp only [AugStateWalk.maxArcLen, WithTop.coe_max, max_assoc]

theorem macroFreeWeightedWalk_project
    {i j : Fin (Fintype.card (AugState D cert hmst))}
    (q : (macroFreeWeightedGraph D cert hmst).Walk i j) :
    ∃ p : AugStateWalk D cert hmst ((outerStateEquiv D cert hmst).symm i) ((outerStateEquiv D cert hmst).symm j),
      p.isMacroFree ∧ ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (macroFreeWeightedGraph D cert hmst) with
  | nil i =>
    refine ⟨.nil _, trivial, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons i mid j w hm rest ih =>
    have hm' := (macroFreeWeightedGraph_mem D cert hmst ((outerStateEquiv D cert hmst).symm i)
      ((outerStateEquiv D cert hmst).symm mid) w).mp (by
        exact Eq.mpr (congrArg₂
          (fun (a b : Fin (Fintype.card (AugState D cert hmst))) =>
            (b,w) ∈ (macroFreeWeightedGraph D cert hmst).adj a)
          ((outerStateEquiv D cert hmst).apply_symm_apply i)
          ((outerStateEquiv D cert hmst).apply_symm_apply mid)) hm)
    obtain ⟨k,hk,hfree,hw⟩ := hm'
    obtain ⟨p,hp,hcarry⟩ := ih
    refine ⟨.cons k hk p, ⟨hfree,hp⟩, ?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hcarry _ (ha.trans (le_max_left _ _)), hw]
    simp only [AugStateWalk.maxArcLen, WithTop.coe_max, max_assoc]

end SSSP.Outer
