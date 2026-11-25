import SSSP.Outer.StarSweepCorrectness
import SSSP.Outer.OuterBottleneckConstruction
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

structure OuterStarValues where
  incoming : AugState D cert hmst → WithTop ℝ
  outgoing : AugState D cert hmst → WithTop ℝ
  threshold : AugState D cert hmst → WithTop ℝ
  incoming_eq : incoming = augI_star D cert hmst
  outgoing_eq : outgoing = augO_star D cert hmst
  threshold_eq : threshold = augTheta D cert hmst

noncomputable def certifiedIncomingStarValues
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    Comp {f : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ //
      ∀ z, f (outerStateEquiv D cert hmst z) = augI_star D cert hmst z} :=
  ⟨⟨(buildIncomingStarValues D cert hmst trees htrees).val,
    buildIncomingStarValues_correct D cert hmst trees htrees⟩,
    (buildIncomingStarValues D cert hmst trees htrees).trace⟩
noncomputable def certifiedOutgoingStarValues
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    Comp {f : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ //
      ∀ z, f (outerStateEquiv D cert hmst z) = augO_star D cert hmst z} :=
  ⟨⟨(buildOutgoingStarValues D cert hmst trees htrees).val,
    buildOutgoingStarValues_correct D cert hmst trees htrees⟩,
    (buildOutgoingStarValues D cert hmst trees htrees).trace⟩

noncomputable def certifiedMaxTable {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    Comp {f : Fin n → WithTop ℝ // ∀ i, f i = max (a i) (b0 i)} :=
  ⟨⟨(buildMaxTableAux a b0 (List.finRange n)).val, by
    intro i; rw [buildMaxTableAux_val]; simp only [List.mem_finRange, ↓reduceIte]⟩,
    (buildMaxTableAux a b0 (List.finRange n)).trace⟩

theorem certifiedMaxTable_cost {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    (certifiedMaxTable a b0).cost = 7 * n := by
  change (buildMaxTableAux a b0 (List.finRange n)).cost = _
  rw [buildMaxTableAux_cost, List.length_finRange]
  omega

noncomputable def buildOuterStarValues
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) : Comp (OuterStarValues D cert hmst) :=
  Comp.bind (certifiedIncomingStarValues D cert hmst trees htrees) fun i =>
  Comp.bind (certifiedOutgoingStarValues D cert hmst trees htrees) fun o =>
  Comp.bind (certifiedMaxTable i.val o.val) fun maxima =>
  Comp.pure {
    incoming := fun z => i.val (outerStateEquiv D cert hmst z)
    outgoing := fun z => o.val (outerStateEquiv D cert hmst z)
    threshold := fun z => maxima.val (outerStateEquiv D cert hmst z)
    incoming_eq := funext i.property
    outgoing_eq := funext o.property
    threshold_eq := by
      funext z
      exact (maxima.property _).trans (congrArg₂ max (i.property z) (o.property z)) }

set_option maxHeartbeats 0 in
theorem buildOuterStarValues_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST) :
    (buildOuterStarValues D cert hmst trees htrees).cost ≤ 4100 * (G.m + G.n) := by
  have hi := buildIncomingStarValues_cost D cert hmst trees htrees
  have ho := buildOutgoingStarValues_cost D cert hmst trees htrees
  have hx := certifiedMaxTable_cost
    (certifiedIncomingStarValues D cert hmst trees htrees).val.val
    (certifiedOutgoingStarValues D cert hmst trees htrees).val.val
  change (buildMaxTableAux (certifiedIncomingStarValues D cert hmst trees htrees).val.val
      (certifiedOutgoingStarValues D cert hmst trees htrees).val.val
      (List.finRange (Fintype.card (AugState D cert hmst)))).cost =
    7 * Fintype.card (AugState D cert hmst) at hx
  have hn := card_augState_le D cert hmst
  simp only [buildOuterStarValues, Comp.bind_cost', Comp.pure_cost, add_zero]
  change (buildIncomingStarValues D cert hmst trees htrees).cost +
    ((buildOutgoingStarValues D cert hmst trees htrees).cost +
    (buildMaxTableAux (certifiedIncomingStarValues D cert hmst trees htrees).val.val
      (certifiedOutgoingStarValues D cert hmst trees htrees).val.val
      (List.finRange (Fintype.card (AugState D cert hmst)))).cost) ≤ _
  omega
end SSSP.Outer
