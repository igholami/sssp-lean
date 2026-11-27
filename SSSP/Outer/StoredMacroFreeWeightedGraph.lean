import SSSP.Outer.StoredAugmentedStateGraph
import SSSP.Primitives.WeightedAdjacency

/-! Build the weighted macro-free graph from actual retained numeric arc rows.
Filtering reads the four stored fields, tests the tag and retains each output
row. Weighted adjacency is constructed by its implemented bucket pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data)

noncomputable def readStoredMacroFreeRows : List (Fin network.arcs.size) →
    Comp (List (StoredAugmentedArc data))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emitN .arrayRead 4 network.arcs[e.val]) fun row =>
    Comp.bind (Comp.emit .wordCmp row.kind.isMacro) fun macroFlag =>
    Comp.bind (Comp.emit .branch macroFlag) fun skip =>
    Comp.bind (readStoredMacroFreeRows rest) fun tail =>
      if skip then Comp.pure tail else Comp.emit .arrayWrite (row::tail)

@[simp] theorem readStoredMacroFreeRows_val (ids : List (Fin network.arcs.size)) :
    (readStoredMacroFreeRows network ids).val =
      ids.filterMap (fun e => if network.arcs[e.val].kind.isMacro then none else some network.arcs[e.val]) := by
  induction ids with
  | nil => rfl
  | cons e rest ih =>
    simp only [readStoredMacroFreeRows,Comp.bind_val',Comp.emitN_val,Comp.emit_val,ih,List.filterMap_cons]
    cases network.arcs[e.val].kind.isMacro <;> rfl

 theorem readStoredMacroFreeRows_length (ids : List (Fin network.arcs.size)) :
    (readStoredMacroFreeRows network ids).val.length ≤ ids.length := by
  rw [readStoredMacroFreeRows_val]
  exact List.length_filterMap_le _ _

 theorem readStoredMacroFreeRows_cost (ids : List (Fin network.arcs.size)) :
    (readStoredMacroFreeRows network ids).cost ≤ 7*ids.length := by
  induction ids with
  | nil => rfl
  | cons e rest ih =>
    unfold readStoredMacroFreeRows
    simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,Comp.emit_cost,Comp.emit_val,List.length_cons]
    split <;> simp only [Comp.pure_cost,Comp.emit_cost] <;> omega

noncomputable def buildStoredMacroFreeWeightedGraph : Comp WeightedDigraph :=
  Comp.bind (readStoredMacroFreeRows network (List.finRange network.arcs.size)) fun rows =>
    buildWeightedGraph StoredAugmentedArc.source StoredAugmentedArc.target StoredAugmentedArc.length rows
      (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)

 theorem buildStoredMacroFreeWeightedGraph_cost :
    (buildStoredMacroFreeWeightedGraph network).cost ≤ data.size+12*network.arcs.size := by
  have hr := readStoredMacroFreeRows_cost network (List.finRange network.arcs.size)
  have hl := readStoredMacroFreeRows_length network (List.finRange network.arcs.size)
  simp only [List.length_finRange] at hr hl
  unfold buildStoredMacroFreeWeightedGraph
  rw [Comp.bind_cost',buildWeightedGraph_cost]
  omega

 theorem buildStoredMacroFreeWeightedGraph_mem (u v : Fin data.size) (weight : ℝ) :
    (v,weight)∈(buildStoredMacroFreeWeightedGraph network).val.adj u ↔
      ∃e : Fin network.arcs.size,
        network.arcs[e.val].source=u ∧ network.arcs[e.val].target=v ∧
        network.arcs[e.val].kind.isMacro=false ∧ network.arcs[e.val].length=weight := by
  change (v,weight) ∈ (buildWeightedGraph StoredAugmentedArc.source StoredAugmentedArc.target
    StoredAugmentedArc.length (readStoredMacroFreeRows network (List.finRange network.arcs.size)).val
    (fun row _ => row.length_eq.symm ▸ augArcLen_nonneg D cert hmst row.kind)).val.adj u ↔ _
  rw [buildWeightedGraph_mem,readStoredMacroFreeRows_val]
  constructor
  · rintro ⟨row,hm,hs,ht,hw⟩
    obtain ⟨e,he,hrow⟩ := List.mem_filterMap.mp hm
    cases hmacro : network.arcs[e.val].kind.isMacro with
    | true => simp only [hmacro,ite_true] at hrow;cases hrow
    | false =>
      simp only [hmacro,Bool.false_eq_true,ite_false,Option.some.injEq] at hrow
      subst row
      exact ⟨e,hs,ht,hmacro,hw⟩
  · rintro ⟨e,hs,ht,hmacro,hw⟩
    refine ⟨network.arcs[e.val],?_,hs,ht,hw⟩
    apply List.mem_filterMap.mpr
    exact ⟨e,List.mem_finRange _,by simp only [hmacro,Bool.false_eq_true,ite_false]⟩

end SSSP.Outer
