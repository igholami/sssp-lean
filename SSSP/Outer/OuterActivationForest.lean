import SSSP.Outer.OuterActivationClasses
import SSSP.Local.ClassOrderReconstructionCost

/-! The actual outer activation-event class stream drives integer-bucket
ordering and Kruskal reconstruction. This forest covers the state-to-owner
stream; block and corridor event streams must be combined separately. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

structure OuterActivationForest (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ) (states : List (Fin n)) where
  events : List (ClassifiedJoinRecord p.support.grid (n+G.n))
  originals_eq : events.map ClassifiedJoinRecord.original =
    states.filterMap (outerActivationRecord index threshold)
  forest : ClassedJoinForest events

noncomputable def buildOuterActivationForest (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (states : List (Fin n)) : Comp (OuterActivationForest p index threshold states) :=
  let events := buildOuterActivationClasses p index threshold hthreshold states
  let forest := buildClassedJoinForest events.val
  { val := {
      events := events.val
      originals_eq := buildOuterActivationClasses_originals p index threshold hthreshold states
      forest := forest.val }
    trace := events.trace ++ forest.trace }

theorem OuterActivationForest.threshold
    {p : OuterGridPreparation D cert hmst} {n : ℕ}
    {index : AugState D cert hmst ≃ Fin n} {threshold : Fin n → WithTop ℝ}
    {states : List (Fin n)} (out : OuterActivationForest p index threshold states)
    (i : Fin p.support.grid.len) (u v : Fin (n+G.n)) :
    (out.forest.index.query u v).val ≤ (p.support.grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (strictThresholdRecordEdge
        (states.filterMap (outerActivationRecord index threshold))
        (2*p.support.grid.base i)) u v := by
  rw [← out.originals_eq]
  exact out.forest.threshold i u v

theorem buildOuterActivationForest_cost (p : OuterGridPreparation D cert hmst)
    {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀ v, threshold v = augTheta D cert hmst (index.symm v))
    (states : List (Fin n)) :
    (buildOuterActivationForest p index threshold hthreshold states).cost ≤
      2*p.support.grid.len +
        (170+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*states.length +
        3*(n+G.n)*ufB1 (n+G.n)+40*(n+G.n)+1+
        1100*treeQueryOverhead*(n+G.n+states.length+1) := by
  let events := buildOuterActivationClasses p index threshold hthreshold states
  let forest := buildClassedJoinForest events.val
  have he := buildOuterActivationClasses_cost p index threshold hthreshold states
  have hl := buildOuterActivationClasses_length p index threshold hthreshold states
  have hf := buildClassedJoinForest_cost events.val
    (show 1 ≤ n+G.n by have hn := G.n_pos; omega)
  change events.cost ≤ _ at he
  change events.val.length ≤ _ at hl
  change forest.cost ≤ _ at hf
  unfold buildOuterActivationForest
  simp only [Comp.cost, List.length_append]
  change events.cost+forest.cost ≤ _
  nlinarith

end SSSP.Outer
