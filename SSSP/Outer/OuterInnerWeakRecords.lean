import SSSP.Outer.OuterInnerWeakBoundary
import SSSP.Outer.OuterInnerPredicateSCC

/-! Component-local weak boundaries preserve exact original-weight predicate
connectivity in the actual copied record stream. -/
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
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInner_records_weak_predicate
    (out : OuterInnerForest p index parts terminals.trees)
    (boundary : OuterInnerEvent p index parts terminals.trees) (hb : boundary∈out.stream.events) :
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧
      (∀w,P w → w<2*boundary.lower) ∧ (∀w,w≤boundary.lower → P w) ∧
      ∀u v,terminals.partition.part u=terminals.partition.part boundary.original.2.source →
        (Relation.EqvGen (thresholdRecordEdge out.records boundary.lower) u v ↔
          Relation.EqvGen (outerInnerPredicateEdge terminals out P) u v) := by
  obtain ⟨P,hzero,hdown,hbound,hcontains,hpred⟩ := OuterInnerStream.weak_predicate terminals out.stream boundary hb
  refine ⟨P,hzero,hdown,hbound,hcontains,?_⟩
  intro u v hu
  apply eqvGen_congr_in_group terminals.partition.part ?_ ?_
    (terminals.partition.part boundary.original.2.source) ?_ hu
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    exact OuterInnerForest.records_group_stable terminals out (a,b,w) hr
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
    have hs : e.original.2.source=a := congrArg Prod.fst heq
    have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
    rw [←hs,←ht]
    exact OuterInnerEvent.preserves_terminal p index parts terminals e
  · intro a b ha
    constructor
    · rintro ⟨w,hr,hw⟩
      rw [out.records_eq] at hr
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs : e.original.2.source=a := congrArg Prod.fst heq
      have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
      have hweight : e.lower=w := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
      have hsame := OuterInnerEvent.same_group_block terminals e boundary (by rw [hs];exact ha)
      have hP := (hpred e (out.ordered_perm.mem_iff.mp he) hsame).mp (hweight.trans_le hw)
      refine ⟨e.original.2.weight,List.mem_map.mpr ⟨e,he,?_⟩,hP⟩
      exact Prod.ext hs (Prod.ext ht rfl)
    · rintro ⟨w,hr,hw⟩
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
      have hs : e.original.2.source=a := congrArg Prod.fst heq
      have ht : e.original.2.target=b := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
      have hweight : e.original.2.weight=w := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
      have hsame := OuterInnerEvent.same_group_block terminals e boundary (by rw [hs];exact ha)
      have hw' : P e.original.2.weight := by rw [hweight];exact hw
      have hle := (hpred e (out.ordered_perm.mem_iff.mp he) hsame).mpr hw'
      refine ⟨e.lower,?_,hle⟩
      rw [out.records_eq]
      exact List.mem_map.mpr ⟨e,he,Prod.ext hs (Prod.ext ht rfl)⟩

end SSSP.Outer
