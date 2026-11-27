import SSSP.Outer.OuterInnerForestSemantics
import SSSP.Primitives.KruskalNodeWitness
import SSSP.Primitives.TerminalParentLCA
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
theorem buildOuterInnerForest_nonzero_event_witness
    (w : Fin (parts.size+(buildOuterInnerForest p index parts terminals.trees).val.records.length))
    (hw : (buildOuterInnerForest p index parts terminals.trees).val.index.height w≠0) :
    ∃event∈(buildOuterInnerForest p index parts terminals.trees).val.stream.events,event.lower=(buildOuterInnerForest p index parts terminals.trees).val.index.height w ∧
      event.original.2.source≠event.original.2.target ∧
      (buildOuterInnerForest p index parts terminals.trees).val.index.forest.lca
        ((buildOuterInnerForest p index parts terminals.trees).val.index.leaf event.original.2.source)
        ((buildOuterInnerForest p index parts terminals.trees).val.index.leaf event.original.2.target)=some w := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  have hh : out.index.height=_ := buildOuterInnerForest_height terminals
  rw [show (buildOuterInnerForest p index parts terminals.trees).val.index.height=_ from hh] at hw
  obtain ⟨e,he,hn,hwf,hne,hl⟩ := buildKruskalMerges_nonzero_event_lca_witness
    (enumeratedKruskalLeaf out.records) (enumeratedKruskalLeaf_injective out.records)
    (enumerateKruskalEvents out.records).val (enumerateKruskalEvents_order out.records)
    (enumerateKruskalEvents_leaf_floor out.records) out.index.forest (buildOuterInnerForest_parent terminals) w hw
  let record : WeightedMergeRecord parts.size := (e.src,e.dst,e.weight)
  have hr : record∈out.records := by
    have hm : record∈(enumerateKruskalEvents out.records).val.map (fun f => (f.src,f.dst,f.weight)) :=
      List.mem_map.mpr ⟨e,he,rfl⟩
    simpa only [enumerateKruskalEvents_records] using hm
  rw [out.records_eq] at hr
  obtain ⟨event,hm,heq⟩ := List.mem_map.mp hr
  have hs : event.original.2.source=e.src := congrArg Prod.fst heq
  have ht : event.original.2.target=e.dst := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
  have hweight : event.lower=e.weight := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
  refine ⟨event,out.ordered_perm.mem_iff.mp hm,?_,?_,?_⟩
  · exact hweight.trans (hwf.trans (congrFun hh w).symm)
  · simpa only [hs,ht] using hne
  · change out.index.forest.lca (out.index.leaf event.original.2.source) (out.index.leaf event.original.2.target)=some w
    rw [show out.index.leaf=_ from buildOuterInnerForest_leaf terminals,hs,ht]
    exact hl

theorem buildOuterInnerForest_leaf_injective :
    Function.Injective (buildOuterInnerForest p index parts terminals.trees).val.index.leaf := by
  rw [buildOuterInnerForest_leaf terminals]
  exact enumeratedKruskalLeaf_injective _

theorem buildOuterInnerForest_leaf_is_leaf (u : Fin parts.size) :
    let out := (buildOuterInnerForest p index parts terminals.trees).val
    ∀q,out.index.forest.parent q≠some (out.index.leaf u) := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  change ∀q,out.index.forest.parent q≠some (out.index.leaf u)
  rw [show out.index.forest.parent=_ from buildOuterInnerForest_parent terminals,
    show out.index.leaf=_ from buildOuterInnerForest_leaf terminals]
  exact buildKruskalMerges_leaf_noIncoming _ _ (enumerateKruskalEvents_leaf_floor out.records) u

theorem buildOuterInnerForest_leaf_parent_event_witness (u : Fin parts.size)
    (q : Fin (parts.size+(buildOuterInnerForest p index parts terminals.trees).val.records.length))
    (hp : (buildOuterInnerForest p index parts terminals.trees).val.index.forest.parent
      ((buildOuterInnerForest p index parts terminals.trees).val.index.leaf u)=some q) :
    ∃e∈(buildOuterInnerForest p index parts terminals.trees).val.stream.events,
      ∃v : Fin parts.size,(v=e.original.2.source ∨ v=e.original.2.target) ∧ v≠u ∧
      (buildOuterInnerForest p index parts terminals.trees).val.index.forest.lca
      ((buildOuterInnerForest p index parts terminals.trees).val.index.leaf u)
      ((buildOuterInnerForest p index parts terminals.trees).val.index.leaf v)=some q := by
  let out := (buildOuterInnerForest p index parts terminals.trees).val
  have hpos : 0<out.index.height q := buildOuterInnerForest_parent_positive terminals _ _ hp
  obtain ⟨e,he,hw,hne,hl⟩ := buildOuterInnerForest_nonzero_event_witness terminals q (ne_of_gt hpos)
  have ha := out.index.forest.lca_is_common_ancestor hl
  have hinj := buildOuterInnerForest_leaf_injective terminals
  have hleaf := buildOuterInnerForest_leaf_is_leaf terminals u
  by_cases hu : u=e.original.2.source
  · refine ⟨e,he,e.original.2.target,Or.inr rfl,by rw [hu];exact Ne.symm hne,?_⟩
    exact leaf_parent_lca out.index.forest hp hleaf (fun h => hne (hu.symm.trans (hinj h))) ha.2
  · exact ⟨e,he,e.original.2.source,Or.inl rfl,Ne.symm hu,
      leaf_parent_lca out.index.forest hp hleaf (fun h => hu (hinj h)) ha.1⟩

end SSSP.Outer
