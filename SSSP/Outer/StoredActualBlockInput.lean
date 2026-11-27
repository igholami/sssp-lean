import SSSP.Outer.StoredAugmentedBlockPartition
import SSSP.Local.StoredPartitionAtomGraphConstruction
import SSSP.Primitives.PartitionMaterializationFromEdges

/-! Numeric block graph inputs retain actual nonmacro arc IDs, bucket them by
returned component labels, and share one packed local-vertex index. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (state : StoredAugmentedStateGraph data) (blocks : StoredAugmentedBlockPartition data)

noncomputable def readStoredNonMacroArcIDs : List (Fin state.graph.M) → Comp (List (Fin state.graph.M))
  | [] => Comp.pure []
  | e :: rest =>
      Comp.bind (Comp.emit .arrayRead state.network.arcs[e.val].kind) fun kind =>
      Comp.bind (Comp.emitN .wordCmp 2 kind.isMacro) fun macroFlag =>
      Comp.bind (Comp.emit .branch macroFlag) fun skip =>
      Comp.bind (readStoredNonMacroArcIDs rest) fun tail =>
        if skip then Comp.pure tail else Comp.emit .arrayWrite (e::tail)

@[simp] theorem readStoredNonMacroArcIDs_val (ids : List (Fin state.graph.M)) :
    (readStoredNonMacroArcIDs state ids).val=ids.filter (fun e => !state.network.arcs[e.val].kind.isMacro) := by
  induction ids with
  | nil => rfl
  | cons e rest ih =>
      simp only [readStoredNonMacroArcIDs,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]
      cases hm : state.network.arcs[e.val].kind.isMacro <;> simp [hm]

 theorem readStoredNonMacroArcIDs_cost (ids : List (Fin state.graph.M)) :
    (readStoredNonMacroArcIDs state ids).cost≤5*ids.length := by
  induction ids with
  | nil => rfl
  | cons e rest ih =>
      unfold readStoredNonMacroArcIDs
      simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val]
      split <;> simp only [Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

 theorem readStoredNonMacroArcIDs_mem (ids : List (Fin state.graph.M)) (e : Fin state.graph.M) :
    e∈(readStoredNonMacroArcIDs state ids).val ↔ e∈ids ∧ state.network.arcs[e.val].kind.isMacro=false := by
  simp [readStoredNonMacroArcIDs_val]

structure StoredActualBlockInput where
  input : PartitionAtomInput state.graph blocks.size
  part_eq : input.part=blocks.stateBlock
  nonmacro : ∀p e,e∈input.arcs p → state.network.arcs[e.val].kind.isMacro=false
  complete : ∀p e,state.network.arcs[e.val].kind.isMacro=false →
    blocks.stateBlock (state.graph.src e)=p → blocks.stateBlock (state.graph.dst e)=p →
      state.graph.src e≠state.graph.dst e → e∈input.arcs p
  arcs_nodup : ∀p,(input.arcs p).Nodup

noncomputable def buildStoredActualBlockInput : Comp (StoredActualBlockInput state blocks) := by
  let ids := readStoredNonMacroArcIDs state (List.finRange state.graph.M)
  let records := materializePartitionFromEdges state.graph.src state.graph.dst blocks.stateBlock ids.val
  have hmem : ∀p v,v∈records.val.vertices p ↔ blocks.stateBlock v=p :=
    materializePartitionFromEdges_mem_vertices _ _ _ _
  have hvertices : ∀p,(records.val.vertices p).Nodup := by
    intro p
    rw [materializePartitionFromEdges_vertices]
    exact (List.nodup_finRange _).filter _
  have hids : ids.val.Nodup := by
    rw [readStoredNonMacroArcIDs_val]
    exact (List.nodup_finRange _).filter _
  have harcs : ∀p,(records.val.arcs p).Nodup := by
    intro p
    rw [materializePartitionFromEdges_arcs]
    exact hids.filter _
  let packing := buildPartitionVertexPacking blocks.stateBlock records.val.vertices hmem hvertices
  let input : PartitionAtomInput state.graph blocks.size := {
    part := blocks.stateBlock
    part_surj := fun p => ⟨blocks.representative p,blocks.representative_eq p⟩
    vertices := records.val.vertices
    arcs := records.val.arcs
    vertices_mem := hmem
    vertices_nodup := hvertices
    arcs_sound := fun p e he =>
      ((materializePartitionFromEdges_mem_arcs _ _ _ _ p e).mp he).2
    packing := packing.val }
  exact {
    val := {
      input := input
      part_eq := rfl
      nonmacro := fun p e he =>
        ((readStoredNonMacroArcIDs_mem state (List.finRange state.graph.M) e).mp
          ((materializePartitionFromEdges_mem_arcs _ _ _ _ p e).mp he).1).2
      complete := fun p e hm hs ht hn =>
        (materializePartitionFromEdges_mem_arcs _ _ _ _ p e).mpr
          ⟨(readStoredNonMacroArcIDs_mem state (List.finRange state.graph.M) e).mpr
            ⟨List.mem_finRange _,hm⟩,hs,ht,hn⟩
      arcs_nodup := harcs }
    trace := ids.trace++records.trace++packing.trace }

theorem buildStoredActualBlockInput_cost :
    (buildStoredActualBlockInput state blocks).cost≤14*state.graph.N+19*state.graph.M := by
  let ids := readStoredNonMacroArcIDs state (List.finRange state.graph.M)
  let records := materializePartitionFromEdges state.graph.src state.graph.dst blocks.stateBlock ids.val
  have hmem : ∀p v,v∈records.val.vertices p ↔ blocks.stateBlock v=p :=
    materializePartitionFromEdges_mem_vertices _ _ _ _
  have hvertices : ∀p,(records.val.vertices p).Nodup := by
    intro p
    rw [materializePartitionFromEdges_vertices]
    exact (List.nodup_finRange _).filter _
  let packing := buildPartitionVertexPacking blocks.stateBlock records.val.vertices hmem hvertices
  have hr := readStoredNonMacroArcIDs_cost state (List.finRange state.graph.M)
  simp only [List.length_finRange] at hr
  have hl : ids.val.length≤state.graph.M := by
    rw [readStoredNonMacroArcIDs_val]
    simpa only [List.length_finRange] using List.length_filter_le
      (fun e : Fin state.graph.M => !state.network.arcs[e.val].kind.isMacro) (List.finRange state.graph.M)
  have hm := materializePartitionFromEdges_cost state.graph.src state.graph.dst blocks.stateBlock ids.val
  have hp := buildPartitionVertexPacking_cost blocks.stateBlock records.val.vertices hmem hvertices
  have hs : (∑p : Fin blocks.size,(records.val.vertices p).length)=state.graph.N := by
    simp only [records,materializePartitionFromEdges_vertices]
    have hh := bucket_sum_length blocks.stateBlock id (List.finRange state.graph.N)
    simp only [List.length_map,List.length_finRange] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
  rw [←List.ofFn_eq_map,List.sum_ofFn,hs] at hp
  have hb : blocks.size≤state.graph.N := blocks.size_le
  have hpacking : packing.cost≤8*state.graph.N := by
    change packing.cost=state.graph.N+3*blocks.size+4*state.graph.N at hp
    omega
  unfold buildStoredActualBlockInput
  simp only [Comp.cost,List.length_append]
  change ids.cost+records.cost+packing.cost≤_
  change ids.cost≤_ at hr
  change records.cost≤_ at hm
  omega

end SSSP.Outer
