import SSSP.Local.HierarchyRankProjection
import SSSP.Primitives.DirectedAdjacency
import SSSP.Primitives.StoredTopoRanks

/-! One global provenance graph and an actual stored topological rank table for
hierarchy roots and splitting children. Acyclicity is a proof obligation. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
  (height : Fin k → ℝ) (leaf : Fin states → Fin k)
  (src dst : Fin m → Fin states) (weight : Fin m → ℝ)

noncomputable def scanHierarchyRankArcs : List (Fin m) → Comp (List (HierarchyRankRecord m k))
  | [] => Comp.pure []
  | e::rest => Comp.bind (projectHierarchyRankArc F queries height leaf src dst weight e) fun projected =>
      Comp.bind (Comp.emit .branch projected) fun projected =>
      Comp.bind (scanHierarchyRankArcs rest) fun tail => match projected with
        | none => Comp.pure tail
        | some record => Comp.emit .arrayWrite (record::tail)

 theorem scanHierarchyRankArcs_val (arcs : List (Fin m)) :
    (scanHierarchyRankArcs F queries height leaf src dst weight arcs).val=
      arcs.filterMap (hierarchyRankProjectionSpec F height leaf src dst weight) := by
  induction arcs with
  | nil => rfl
  | cons e rest ih =>
    simp only [scanHierarchyRankArcs,Comp.bind_val',Comp.emit_val,projectHierarchyRankArc_val,ih,List.filterMap_cons]
    cases hierarchyRankProjectionSpec F height leaf src dst weight e <;> rfl

 theorem scanHierarchyRankArcs_cost (arcs : List (Fin m)) :
    (scanHierarchyRankArcs F queries height leaf src dst weight arcs).cost≤
      (50*treeQueryOverhead+27)*arcs.length := by
  induction arcs with
  | nil => rfl
  | cons e rest ih =>
    have hc := projectHierarchyRankArc_cost F queries height leaf src dst weight e
    simp only [scanHierarchyRankArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases (projectHierarchyRankArc F queries height leaf src dst weight e).val <;>
      simp [Comp.pure_cost,Comp.emit_cost,List.length_cons,Nat.mul_add] <;> omega

noncomputable def buildHierarchyRankGraph : Comp Digraph :=
  Comp.bind (scanHierarchyRankArcs F queries height leaf src dst weight (List.finRange m)) fun records =>
    buildDirectedGraph HierarchyRankRecord.source HierarchyRankRecord.target records

 theorem buildHierarchyRankGraph_adj (u v : Fin k) :
    v∈(buildHierarchyRankGraph F queries height leaf src dst weight).val.adj u ↔
      ∃e record,hierarchyRankProjectionSpec F height leaf src dst weight e=some record ∧
        record.source=u ∧ record.target=v := by
  change v∈(buildDirectedAdjacency HierarchyRankRecord.source HierarchyRankRecord.target
    (scanHierarchyRankArcs F queries height leaf src dst weight (List.finRange m)).val).val u ↔ _
  rw [buildDirectedAdjacency_mem,scanHierarchyRankArcs_val]
  simp only [List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨record,⟨e,he⟩,hu,hv⟩
    exact ⟨e,record,he,hu,hv⟩
  · rintro ⟨e,record,he,hu,hv⟩
    exact ⟨record,⟨e,he⟩,hu,hv⟩

 theorem buildHierarchyRankGraph_cost :
    (buildHierarchyRankGraph F queries height leaf src dst weight).cost≤
      k+(50*treeQueryOverhead+31)*m := by
  have hs := scanHierarchyRankArcs_cost F queries height leaf src dst weight (List.finRange m)
  have hl : (scanHierarchyRankArcs F queries height leaf src dst weight (List.finRange m)).val.length≤m := by
    rw [scanHierarchyRankArcs_val]
    simpa only [List.length_finRange] using List.length_filterMap_le
      (hierarchyRankProjectionSpec F height leaf src dst weight) (List.finRange m)
  simp only [List.length_finRange] at hs
  simp only [buildHierarchyRankGraph,Comp.bind_cost',buildDirectedGraph_cost]
  simp only [Nat.add_mul] at *
  omega

noncomputable def buildHierarchyRankTable
    (hdag : (buildHierarchyRankGraph F queries height leaf src dst weight).val.IsDAG) :
    Comp {rank : Fin k → ℕ //∀e record,
      hierarchyRankProjectionSpec F height leaf src dst weight e=some record → rank record.source<rank record.target} :=
  let graph := buildHierarchyRankGraph F queries height leaf src dst weight
  let ranks := buildStoredTopoRanks graph.val hdag
  ⟨⟨ranks.val.rank,by
    intro e record he
    exact ranks.val.edge_lt _ _ ((buildHierarchyRankGraph_adj F queries height leaf src dst weight _ _).mpr
      ⟨e,record,he,rfl,rfl⟩)⟩,graph.trace++ranks.trace⟩

end SSSP.Local
