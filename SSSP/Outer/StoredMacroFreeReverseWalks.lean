import SSSP.Outer.StoredMacroFreeWeightedReverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data)

theorem storedReverseMacroFreeWeightedGraph_mem_augmented (x y : AugState D cert hmst) (w : ℝ) :
    (data.index y,w)∈(storedReverseMacroFreeWeightedGraph network).adj (data.index x) ↔
      ∃kind,AugHasArc D cert hmst y x kind ∧ kind.isMacro=false ∧ w=augArcLen D cert hmst kind := by
  rw [storedReverseMacroFreeWeightedGraph_transpose,storedMacroFreeWeightedGraph_mem_augmented]

theorem storedAugMacroFreeWalk_reverse_lift {x y : AugState D cert hmst}
    (p : AugStateWalk D cert hmst x y) (hp : p.isMacroFree) :
    ∃ q : (storedReverseMacroFreeWeightedGraph network).Walk
        (data.index y) (data.index x),
      ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction p with
  | nil x =>
    refine ⟨WeightedDigraph.Walk.nil (G := storedReverseMacroFreeWeightedGraph network) _, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons x mid y k hk rest ih =>
    obtain ⟨q,hq⟩ := ih hp.2
    let edge : (storedReverseMacroFreeWeightedGraph network).Walk
        (data.index mid) (data.index x) :=
      .cons (augArcLen D cert hmst k)
        ((storedReverseMacroFreeWeightedGraph_mem_augmented network mid x _).mpr ⟨k,hk,hp.1,rfl⟩)
        (WeightedDigraph.Walk.nil (G := storedReverseMacroFreeWeightedGraph network) _)
    refine ⟨appendWeightedWalk q edge, ?_⟩
    intro a ha
    calc
      _ = carryBottleneck edge (carryBottleneck q a) :=
        carryBottleneck_append (G := storedReverseMacroFreeWeightedGraph network) q edge a
      _ = carryBottleneck edge (max a (rest.maxArcLen : WithTop ℝ)) :=
        congrArg (fun t => carryBottleneck edge t) (hq a ha)
      _ = _ := by
        change max (max a (rest.maxArcLen : WithTop ℝ)) (augArcLen D cert hmst k : WithTop ℝ) = _
        simp only [AugStateWalk.maxArcLen, WithTop.coe_max, max_assoc, max_comm, max_left_comm]

theorem storedReverseMacroFreeWeightedWalk_project
    {i j : Fin data.size}
    (q : (storedReverseMacroFreeWeightedGraph network).Walk i j) :
    ∃ p : AugStateWalk D cert hmst ((data.index).symm j) ((data.index).symm i),
      p.isMacroFree ∧ ∀ a : WithTop ℝ, (0 : WithTop ℝ) ≤ a →
        carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (storedReverseMacroFreeWeightedGraph network) with
  | nil i =>
    refine ⟨.nil _, trivial, ?_⟩
    intro a ha
    simpa only [carryBottleneck, AugStateWalk.maxArcLen, WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons i mid j w hm rest ih =>
    have hm' := (storedReverseMacroFreeWeightedGraph_mem_augmented network ((data.index).symm i)
      ((data.index).symm mid) w).mp (by
        exact Eq.mpr (congrArg₂
          (fun (a b : Fin data.size) =>
            (b,w) ∈ (storedReverseMacroFreeWeightedGraph network).adj a)
          ((data.index).apply_symm_apply i)
          ((data.index).apply_symm_apply mid)) hm)
    obtain ⟨k,hk,hfree,hw⟩ := hm'
    obtain ⟨p,hp,hcarry⟩ := ih
    let tail : AugStateWalk D cert hmst ((data.index).symm mid) ((data.index).symm i) :=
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


end SSSP.Outer
