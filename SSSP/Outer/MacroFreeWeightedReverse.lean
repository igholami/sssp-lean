import SSSP.Outer.MacroFreeWeightedGraph

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def buildReverseMacroFreeWeightedGraph : Comp WeightedDigraph :=
  Comp.bind (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)) fun arcs =>
    buildWeightedGraph (fun r => outerStateEquiv D cert hmst r.2.1)
      (fun r => outerStateEquiv D cert hmst r.1)
      (fun r => augArcLen D cert hmst r.2.2) arcs (fun r _ => augArcLen_nonneg D cert hmst r.2.2)

noncomputable abbrev reverseMacroFreeWeightedGraph : WeightedDigraph :=
  (buildReverseMacroFreeWeightedGraph D cert hmst).val

theorem reverseMacroFreeWeightedGraph_mem (x y : AugState D cert hmst) (w : ℝ) :
    (outerStateEquiv D cert hmst y,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj (outerStateEquiv D cert hmst x) ↔
      ∃ k, AugHasArc D cert hmst y x k ∧ k.isMacro = false ∧ w = augArcLen D cert hmst k := by
  change (outerStateEquiv D cert hmst y,w) ∈
    (buildWeightedGraph (fun r : OuterArcRecord D cert hmst => outerStateEquiv D cert hmst r.2.1)
      (fun r => outerStateEquiv D cert hmst r.1) (fun r => augArcLen D cert hmst r.2.2)
      (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)).val
      (fun r _ => augArcLen_nonneg D cert hmst r.2.2)).val.adj _ ↔ _
  rw [buildWeightedGraph_mem, filterMacroFreeArcs_val]
  constructor
  · rintro ⟨⟨a,b,k⟩, hr, hb, ha, hw⟩
    have hax := (outerStateEquiv D cert hmst).injective ha
    have hby := (outerStateEquiv D cert hmst).injective hb
    dsimp only at hax hby hw hr
    subst a; subst b
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hr
    exact ⟨k,(mem_outerArcList_iff D cert hmst y x k).mp hm, by simpa using hk, hw.symm⟩
  · rintro ⟨k,hm,hk,hw⟩
    exact ⟨(y,x,k), List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst y x k).mpr hm,
      by simp [hk]⟩,rfl,rfl,hw.symm⟩

theorem buildReverseMacroFreeWeightedGraph_cost :
    (buildReverseMacroFreeWeightedGraph D cert hmst).cost ≤ 90 * (G.m + G.n) := by
  have hf := filterMacroFreeArcs_cost D cert hmst (outerArcList D cert hmst)
  have hl : (filterMacroFreeArcs D cert hmst (outerArcList D cert hmst)).val.length ≤
      (outerArcList D cert hmst).length := by
    rw [filterMacroFreeArcs_val]; exact List.length_filter_le _ _
  have ha := outerArcList_length_le D cert hmst
  have hn := card_augState_le D cert hmst
  unfold buildReverseMacroFreeWeightedGraph
  rw [Comp.bind_cost', buildWeightedGraph_cost]
  omega

theorem augMacroFreeWalk_reverse_lift {x y : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (hp : p.isMacroFree) :
    ∃ q : (reverseMacroFreeWeightedGraph D cert hmst).Walk
        (outerStateEquiv D cert hmst y) (outerStateEquiv D cert hmst x),
      ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction p with
  | nil x =>
    refine ⟨WeightedDigraph.Walk.nil (G := reverseMacroFreeWeightedGraph D cert hmst) _, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons x mid y k hk rest ih =>
    obtain ⟨q,hq⟩ := ih hp.2
    let edge : (reverseMacroFreeWeightedGraph D cert hmst).Walk
        (outerStateEquiv D cert hmst mid) (outerStateEquiv D cert hmst x) :=
      .cons (augArcLen D cert hmst k)
        ((reverseMacroFreeWeightedGraph_mem D cert hmst mid x _).mpr ⟨k,hk,hp.1,rfl⟩)
        (WeightedDigraph.Walk.nil (G := reverseMacroFreeWeightedGraph D cert hmst) _)
    refine ⟨appendWeightedWalk q edge, ?_⟩
    intro a ha
    calc
      _ = carryBottleneck edge (carryBottleneck q a) :=
        carryBottleneck_append (G := reverseMacroFreeWeightedGraph D cert hmst) q edge a
      _ = carryBottleneck edge (max a (rest.maxArcLen : WithTop ℝ)) :=
        congrArg (fun t => carryBottleneck edge t) (hq a ha)
      _ = _ := by
        change max (max a (rest.maxArcLen : WithTop ℝ)) (augArcLen D cert hmst k : WithTop ℝ) = _
        simp only [AugStateWalk.maxArcLen, WithTop.coe_max, max_assoc, max_comm, max_left_comm]

theorem reverseMacroFreeWeightedWalk_project
    {i j : Fin (Fintype.card (AugState D cert hmst))}
    (q : (reverseMacroFreeWeightedGraph D cert hmst).Walk i j) :
    ∃ p : AugStateWalk D cert hmst ((outerStateEquiv D cert hmst).symm j) ((outerStateEquiv D cert hmst).symm i),
      p.isMacroFree ∧ ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (reverseMacroFreeWeightedGraph D cert hmst) with
  | nil i =>
    refine ⟨.nil _, trivial, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons i mid j w hm rest ih =>
    have hm' := (reverseMacroFreeWeightedGraph_mem D cert hmst ((outerStateEquiv D cert hmst).symm i)
      ((outerStateEquiv D cert hmst).symm mid) w).mp (by
        exact Eq.mpr (congrArg₂
          (fun (a b : Fin (Fintype.card (AugState D cert hmst))) =>
            (b,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj a)
          ((outerStateEquiv D cert hmst).apply_symm_apply i)
          ((outerStateEquiv D cert hmst).apply_symm_apply mid)) hm)
    obtain ⟨k,hk,hfree,hw⟩ := hm'
    obtain ⟨p,hp,hcarry⟩ := ih
    let tail : AugStateWalk D cert hmst ((outerStateEquiv D cert hmst).symm mid) ((outerStateEquiv D cert hmst).symm i) :=
      .cons k hk (.nil _)
    refine ⟨p.append tail, (AugStateWalk.isMacroFree_append p tail).mpr ⟨hp,⟨hfree,trivial⟩⟩, ?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hcarry _ (ha.trans (le_max_left _ _)), hw]
    simp only [AugStateWalk.maxArcLen_append, tail, AugStateWalk.maxArcLen, WithTop.coe_max, WithTop.coe_zero]
    have hn : (0 : WithTop ℝ) ≤ (augArcLen D cert hmst k : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (augArcLen_nonneg D cert hmst k)
    rw [max_eq_left hn]
    simp only [max_assoc, max_comm, max_left_comm]

end SSSP.Outer

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams

theorem reverseMacroFreeWeightedGraph_transpose
    {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (u v : Fin (Fintype.card (AugState D cert hmst))) (w : ℝ) :
    (v,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj u ↔
      (u,w) ∈ (macroFreeWeightedGraph D cert hmst).adj v := by
  let e := outerStateEquiv D cert hmst
  have hr := reverseMacroFreeWeightedGraph_mem D cert hmst (e.symm u) (e.symm v) w
  have hf := macroFreeWeightedGraph_mem D cert hmst (e.symm v) (e.symm u) w
  have her := congrArg₂
    (fun (a b : Fin (Fintype.card (AugState D cert hmst))) =>
      (b,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj a)
    (e.apply_symm_apply u) (e.apply_symm_apply v)
  have hef := congrArg₂
    (fun (a b : Fin (Fintype.card (AugState D cert hmst))) =>
      (b,w) ∈ (macroFreeWeightedGraph D cert hmst).adj a)
    (e.apply_symm_apply v) (e.apply_symm_apply u)
  exact Eq.mp (congrArg₂ Iff her hef) (hr.trans hf.symm)

end SSSP.Outer
