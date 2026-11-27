import SSSP.Outer.OuterGlobalVertexSeparation
import SSSP.Local.ClassedJoinForestWitness
import SSSP.Primitives.TerminalParentLCA

/-! Every actual global attachment above an unaligned block lies above all
of that block's inner edge weights. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGlobalClassForest_parent_block_edges_lt
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) :
    let source := (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val
    let out := (buildClassedJoinForest source).val
    ∀q,out.index.forest.parent (out.index.leaf (outerGlobalJoinIndex terminals (.inl (.ord ox))))=some q →
      ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e<out.index.height q := by
  let source := (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val
  let out := (buildClassedJoinForest source).val
  let x := outerGlobalJoinIndex terminals (.inl (.ord ox))
  change ∀q,out.index.forest.parent (out.index.leaf x)=some q → _
  intro q hp
  have hpos : 0<out.index.height q := buildClassedJoinForest_parent_positive source _ q hp
  obtain ⟨event,he,hw,hne,hlca⟩ := buildClassedJoinForest_nonzero_event_witness source q (ne_of_gt hpos)
  have hreal : event.original.2.2<2*p.support.grid.base event.classID := by
    simpa only [←event.lower_eq] using event.upper_lt
  have hm : event.original∈source.map ClassifiedJoinRecord.original := List.mem_map.mpr ⟨event,he,rfl⟩
  obtain ⟨a,b,ha,hb,haa,hba,hab⟩ := outerGlobalRecord_active_edge terminals threshold hthreshold cuts hcuts
    event.original hm (2*p.support.grid.base event.classID) hreal
  have hanc := out.index.forest.lca_is_common_ancestor hlca
  have hinj := buildClassedJoinForest_leaf_injective source
  have hleaf := buildClassedJoinForest_leaf_is_leaf source x
  have hbound : ∀(y : OuterJoinVertex D cert hmst) (id : Fin (terminals.partition.size+G.n)),
      outerGlobalJoinIndex terminals y=id → x≠id →
      out.index.forest.IsAncestor q (out.index.leaf id) →
      ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e<out.index.height q := by
    intro y id hid hdiff hanc
    have hl : out.index.forest.lca (out.index.leaf x) (out.index.leaf id)=some q :=
      leaf_parent_lca out.index.forest hp hleaf (fun h => hdiff (hinj h)) hanc
    have hquery : (out.index.query x id).val≤(p.support.grid.base event.classID : WithTop ℝ) := by
      rw [KruskalMergeIndex.query_val]
      change forestBottleneckValue out.index.forest out.index.height out.index.leaf x id≤_
      simp only [forestBottleneckValue,hl,Option.map_some]
      rw [←hw,event.lower_eq]
    have hdiff' : outerGlobalJoinIndex terminals (.inl (.ord ox))≠outerGlobalJoinIndex terminals y := by
      simpa only [hid] using hdiff
    have hc := outerGlobalClassForest_query_block_edges_lt terminals threshold hthreshold cuts hcuts
      B hal hns ox hxB event.classID y hdiff' (by simpa only [hid] using hquery)
    intro e
    exact (hc e).trans_eq (event.lower_eq.symm.trans hw)
  by_cases hx : x=event.original.1
  · exact hbound b event.original.2.1 hb (by rw [hx];exact hne) hanc.2
  · exact hbound a event.original.1 ha hx hanc.1

end SSSP.Outer
