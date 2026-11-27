import SSSP.Outer.OuterInnerCutoff
import SSSP.Outer.OuterInnerNodeWitness
import SSSP.Primitives.GroupedSingletonConnectivity

/-! No actual inner merge can attach a part below its block cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInner_records_below_cutoff_singleton
    (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (u v : Fin parts.size)
    (hu : terminals.partition.part u=terminals.stateTerminal (index (.ord ox)))
    (path : Relation.EqvGen (strictWeightedRecordEdge out.records (p.inputs.cutoff B)) u v) : u=v := by
  apply eqvGen_eq_of_group_no_edges terminals.partition.part ?_ u v ?_ path
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    exact OuterInnerForest.records_group_stable terminals out (a,b,w) hr
  · intro a b ha hab
    obtain ⟨w,hr,hw⟩ := hab
    rw [out.records_eq] at hr
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
    have hs : e.original.2.source=a := congrArg Prod.fst heq
    have hweight : e.lower=w := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
    have hgroup : terminals.partition.part e.original.2.source=terminals.stateTerminal (index (.ord ox)) := by
      rw [hs]
      exact ha.trans hu
    rw [e.original.2.source_eq] at hgroup
    have hB := outerGlobal_same_terminal_ord_block terminals
      (blockStateEquiv _ e.original.1 ((blockMultigraph _ e.original.1).u e.original.2.edge)).val ox hgroup
    have htag : e.original.1=B := by
      simpa only [(blockStateEquiv _ e.original.1 ((blockMultigraph _ e.original.1).u e.original.2.edge)).property,hxB] using hB
    have hcut := OuterInnerStream.lower_ge_cutoff terminals out.stream e (out.ordered_perm.mem_iff.mp he)
    rw [htag,hweight] at hcut
    exact (not_lt_of_ge hcut) hw

theorem buildOuterInnerForest_cutoff_le_parent
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (u : Fin parts.size)
    (hu : terminals.partition.part u=terminals.stateTerminal (index (.ord ox))) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    ∀q,out.index.forest.parent (out.index.leaf u)=some q → p.inputs.cutoff B≤out.index.height q := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change ∀q,out.index.forest.parent (out.index.leaf u)=some q → _
  intro q hp
  by_contra hn
  have hlt : out.index.height q<p.inputs.cutoff B := lt_of_not_ge hn
  obtain ⟨e,he,v,hv,hne,hlca⟩ := buildOuterInnerForest_leaf_parent_event_witness terminals u q hp
  have hquery : forestBottleneckValue out.index.forest out.index.height out.index.leaf u v<
      (p.inputs.cutoff B : WithTop ℝ) := by
    have hl : out.index.forest.lca (out.index.leaf u) (out.index.leaf v)=some q := hlca
    simpa only [forestBottleneckValue,hl] using WithTop.coe_lt_coe.mpr hlt
  have hpath := (buildOuterInnerForest_strict_threshold terminals u v (p.inputs.cutoff B)
    (outerStoredCutoff_pos p B hns)).mp hquery
  exact hne (outerInner_records_below_cutoff_singleton terminals out B ox hxB u v hu hpath).symm

end SSSP.Outer
