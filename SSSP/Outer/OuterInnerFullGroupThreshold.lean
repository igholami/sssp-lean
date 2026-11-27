import SSSP.Outer.OuterPrunedInnerOrder
import SSSP.Outer.OuterInnerConnectivity
import SSSP.Outer.OuterPrunedInnerConnectivity
import SSSP.Primitives.TerminalPrunedNodeWitness
import SSSP.Primitives.GroupedConnectivity

/-! If a block lies below a boundary, its whole computed inner component is
already connected below that boundary. Other interleaved blocks are irrelevant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterPrunedInnerForest buildOuterInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerInner_group_record_threshold (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (x y : Fin parts.size)
    (hx : terminals.partition.part x=terminals.stateTerminal (index (.ord ox)))
    (same : terminals.partition.part x=terminals.partition.part y)
    (W : ℝ) (below : ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge out.records W) x y := by
  let R : Fin parts.size→Fin parts.size→Prop := fun a b =>
    UFOp.union a b∈out.records.map (fun r => UFOp.union r.1 r.2.1)
  have stable : ∀a b,R a b → terminals.partition.part a=terminals.partition.part b := by
    intro a b h
    obtain ⟨r,hr,heq⟩ := List.mem_map.mp h
    cases heq
    exact OuterInnerForest.records_group_stable terminals out r hr
  have hall : Relation.EqvGen R x y :=
    (OuterInnerForest.recordOps_connected_iff p index parts terminals out x y).mpr same
  have hg := eqvGen_restrict_group terminals.partition.part stable (terminals.partition.part x) hall rfl
  apply Relation.EqvGen.mono _ x y hg
  intro a b h
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp h.1
  have hs : r.1=a := UFOp.union.inj heq |>.1
  have ht : r.2.1=b := UFOp.union.inj heq |>.2
  have hgroup : terminals.partition.part r.1=terminals.stateTerminal (index (.ord ox)) := by
    rw [hs]
    exact h.2.trans hx
  have hm := hr
  rw [out.records_eq] at hm
  obtain ⟨event,hev,her⟩ := List.mem_map.mp hm
  have hsrc : event.original.2.source=r.1 := congrArg Prod.fst her
  have hweight : event.lower=r.2.2 := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) her
  rw [←hsrc,event.original.2.source_eq] at hgroup
  have hB := outerGlobal_same_terminal_ord_block terminals
    (blockStateEquiv _ event.original.1 ((blockMultigraph _ event.original.1).u event.original.2.edge)).val ox hgroup
  have htag : event.original.1=B := by
    simpa only [(blockStateEquiv _ event.original.1 ((blockMultigraph _ event.original.1).u event.original.2.edge)).property,hxB] using hB
  have hw : event.original.2.weight<W := by
    rw [event.original.2.weight_eq]
    have hb : ∀(C : Fin (outerRadialParams D cert hmst).numBlocks),C=B →
        ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) C).m,
          (blockMultigraph (outerRadialParams D cert hmst) C).w e<W := by
      intro C heq
      subst C
      exact below
    exact hb event.original.1 htag event.original.2.edge
  refine ⟨r.2.2,?_,?_⟩
  · have hm' : (r.1,r.2.1,r.2.2)∈out.records := hr
    simpa only [hs,ht] using hm'
  · exact hweight ▸ event.lower_le.trans_lt hw

theorem buildOuterPrunedInnerForest_block_height_le
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (W : ℝ) (hW : 0<W)
    (below : ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e<W) :
    let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
    ∀r t,out.result.forest.IsAncestor r (out.result.terminalLeaf t) →
      terminals.partition.part t=terminals.stateTerminal (index (.ord ox)) → out.result.height r≤W := by
  let out := (buildOuterPrunedInnerForest p index parts terminals.trees).val
  change ∀r t,out.result.forest.IsAncestor r (out.result.terminalLeaf t) →
      terminals.partition.part t=terminals.stateTerminal (index (.ord ox)) → out.result.height r≤W
  intro r t ht hgroup
  apply out.result.height_le_of_terminal_bottlenecks r W
  · intro s
    rw [show out.result.height (out.result.terminalLeaf s)=0 from buildOuterPrunedInnerForest_leaf_zero terminals s]
    exact hW.le
  · intro s u hs hu
    have hids : ∀v,out.result.forest.IsAncestor r (out.result.terminalLeaf v) →
        terminals.partition.part v=terminals.partition.part t := by
      intro v hv
      have hc : out.result.forest.sameComponent (out.result.terminalLeaf v) (out.result.terminalLeaf t) :=
        (out.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨r,hv,ht⟩
      exact (buildOuterPrunedInnerForest_root_iff p index parts terminals v t).mp hc
    have hconn := outerInner_group_record_threshold terminals out.source B ox hxB s u
      ((hids s hs).trans hgroup) ((hids s hs).trans (hids u hu).symm) W below
    exact ((buildOuterPrunedInnerForest_strict_threshold terminals s u W hW).mpr hconn).le

end SSSP.Outer
