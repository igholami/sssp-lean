import SSSP.Outer.OuterInnerWeakRecords
import SSSP.Outer.OuterInnerNoActivation
import SSSP.Outer.OuterInnerCutoff
import SSSP.Outer.OuterInnerForestSemantics
import SSSP.Outer.OuterGlobalBlockSeparation
import SSSP.Primitives.WeightedRecordThresholdEqv

/-! Every actual inner node boundary has a concrete downward raw arc
predicate bounded by twice its height and exactly matching its component. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInnerForest_weak_scc
    (boundary : OuterInnerEvent p index parts terminals.trees)
    (hb : boundary∈(buildOuterInnerForest p index parts terminals.trees).val.stream.events) :
    ∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧ (∀w,P w → w≤2*boundary.lower) ∧
      ∀(ox : StateVertex (outerRadialParams D cert hmst)),
        (outerRadialParams D cert hmst).blockOf ox=boundary.original.1 →
        ∀s t : Fin (outerStateGraph D cert hmst).N,
          (outerStateEquiv D cert hmst).symm s=.ord ox →
          let raw := (buildOuterInnerForest p index parts terminals.trees).val
          (forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf
            (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))≤(boundary.lower : WithTop ℝ) ↔
            StateDirSCC (outerStateGraph D cert hmst) (fun e => P ((outerStateGraph D cert hmst).len e))
              s t) := by
  let raw := (buildOuterInnerForest p index parts terminals.trees).val
  obtain ⟨P,hzero,hdown,hbound,hcontains,hrecords⟩ := outerInner_records_weak_predicate terminals raw boundary hb
  refine ⟨P,hzero,hdown,(fun w hw => (hbound w hw).le),?_⟩
  intro ox hxB s t hs
  let y := (outerStateEquiv D cert hmst).symm t
  change forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf
      (parts.part (index (.ord ox))) (parts.part (index ((outerStateEquiv D cert hmst).symm t)))≤(boundary.lower : WithTop ℝ) ↔ _
  have hforest := buildOuterInnerForest_threshold terminals
    (parts.part (index (.ord ox))) (parts.part (index y)) boundary.lower boundary.lower_pos.le
  dsimp only at hforest
  rw [hforest,symmetricThresholdRecord_connectivity_eqv]
  have hsame := outerGlobal_same_unaligned_block terminals boundary.original.1 boundary.original.2.unaligned ox
    (blockStateEquiv _ boundary.original.1 ((blockMultigraph _ boundary.original.1).u boundary.original.2.edge)).val
    hxB (blockStateEquiv _ boundary.original.1 ((blockMultigraph _ boundary.original.1).u boundary.original.2.edge)).property
  have hu : terminals.partition.part (parts.part (index (.ord ox)))=
      terminals.partition.part boundary.original.2.source := by
    rw [boundary.original.2.source_eq]
    exact hsame
  rw [hrecords _ _ hu]
  have hcut := OuterInnerStream.lower_ge_cutoff terminals raw.stream boundary hb
  have hcanonical : boundary.original.2.edge∈(blockMST (outerRadialParams D cert hmst) boundary.original.1).edges := by
    have hh := boundary.original.2.selected
    rw [←List.mem_toFinset,(terminals.trees boundary.original.1).selected_spec,
      (terminals.trees boundary.original.1).tree_eq] at hh
    exact hh
  have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) boundary.original.1 _ hcanonical
  apply outerInnerOriginal_predicate_scc terminals raw boundary.original.1 boundary.original.2.unaligned
    hns ox hxB P hzero hdown (hcontains _ hcut) (2*boundary.lower)
    (by linarith [boundary.lower_pos]) hbound ?_ y s t hs rfl
  intro z hz th hth hlt
  exact (not_lt_of_ge (outerInnerEvent_twice_lower_lt_theta boundary z hz th hth).le) hlt

end SSSP.Outer
