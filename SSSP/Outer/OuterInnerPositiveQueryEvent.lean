import SSSP.Outer.OuterInnerNodeWitness
import SSSP.Outer.OuterInnerConnectivity

/-! A finite positive actual inner query has an emitted event at exactly its
height and in exactly its computed component group. -/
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

theorem buildOuterInnerForest_positive_query_event (u v : Fin parts.size) (H : ℝ) (hH : 0<H)
    (hvalue : let raw := (buildOuterInnerForest p index parts terminals.trees).val
      forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf u v=(H : WithTop ℝ)) :
    ∃e∈(buildOuterInnerForest p index parts terminals.trees).val.stream.events,e.lower=H ∧
      terminals.partition.part e.original.2.source=terminals.partition.part u := by
  let raw := (buildOuterInnerForest p index parts terminals.trees).val
  change forestBottleneckValue raw.index.forest raw.index.height raw.index.leaf u v=_ at hvalue
  cases hc : raw.index.forest.lca (raw.index.leaf u) (raw.index.leaf v) with
  | none =>
    simp only [forestBottleneckValue,hc] at hvalue
    exact False.elim ((ne_of_lt (WithTop.coe_lt_top H)) hvalue.symm)
  | some C =>
    have hh : raw.index.height C=H := by
      simp only [forestBottleneckValue,hc] at hvalue
      exact WithTop.coe_injective hvalue
    have hnonzero : raw.index.height C≠0 := by rw [hh];exact ne_of_gt hH
    obtain ⟨e,he,hw,hne,hl⟩ := buildOuterInnerForest_nonzero_event_witness terminals C hnonzero
    have ha := (raw.index.forest.lca_is_common_ancestor hl).1
    have hb := (raw.index.forest.lca_is_common_ancestor hc).1
    have hsame : raw.index.forest.sameComponent (raw.index.leaf e.original.2.source) (raw.index.leaf u) :=
      (raw.index.forest.sameComponent_iff_exists_common _ _).mpr ⟨C,ha,hb⟩
    exact ⟨e,he,hw.trans hh,(buildOuterInnerForest_root_iff p index parts terminals _ _).mp hsame⟩

end SSSP.Outer
