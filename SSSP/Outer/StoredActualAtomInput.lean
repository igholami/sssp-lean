import SSSP.Outer.StoredOuterPartPartition
import SSSP.Outer.StoredAugmentedStateGraph
import SSSP.Outer.StoredAugmentedBlockPartition
import SSSP.Local.StoredPartitionAtomCounts

/-! Build atom-input tables on the returned numeric augmented state graph.
The actual UF part IDs, member/arc buckets and shared vertex packing are
retained; quotient/canonical IDs occur in erased correspondence proofs only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildStoredOuterPartPartition
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (ctx : OuterGridCtx D cert hmst) (state : StoredAugmentedStateGraph data)

noncomputable def readActualPartBlock (blocks : StoredAugmentedBlockPartition data)
    (parts : StoredOuterParts ctx state.network) (p : Fin parts.partition.size) : Comp (Fin blocks.size) :=
  Comp.bind (Comp.emit .arrayRead (parts.partition.representative p)) fun representative =>
  Comp.bind (Comp.emit .arrayRead (blocks.stateBlock representative)) fun block => Comp.emit .arrayWrite block

@[simp] theorem readActualPartBlock_val (blocks : StoredAugmentedBlockPartition data)
    (parts : StoredOuterParts ctx state.network) (p : Fin parts.partition.size) :
    (readActualPartBlock ctx state blocks parts p).val=blocks.stateBlock (parts.partition.representative p) := rfl
@[simp] theorem readActualPartBlock_cost (blocks : StoredAugmentedBlockPartition data)
    (parts : StoredOuterParts ctx state.network) (p : Fin parts.partition.size) :
    (readActualPartBlock ctx state blocks parts p).cost=3 := rfl

structure StoredActualAtomInput where
  parts : StoredOuterParts ctx state.network
  blocks : StoredAugmentedBlockPartition data
  partBlock : Fin parts.partition.size → Fin blocks.size
  partBlock_eq : ∀p,partBlock p=blocks.stateBlock (parts.partition.representative p)
  input : PartitionAtomInput state.graph parts.partition.size
  part_eq : input.part=parts.partition.part
  vertices_eq : input.vertices=parts.records.vertices
  arcs_eq : input.arcs=parts.records.arcs
  complete : ∀p e,input.part (state.graph.src e)=p → input.part (state.graph.dst e)=p →
    state.graph.src e≠state.graph.dst e → e∈input.arcs p
  arcs_nodup : ∀p,(input.arcs p).Nodup

noncomputable def buildStoredActualAtomInputWithBlocks (blocks : StoredAugmentedBlockPartition data) :
    Comp (StoredActualAtomInput ctx state) :=
  Comp.bindWith (buildStoredOuterParts ctx state.network) fun parts hparts => by
    have hvertices : ∀p,(parts.records.vertices p).Nodup := by
      cases hparts
      intro p
      change ((materializePartition _ _ _).val.vertices p).Nodup
      rw [materializePartition_vertices]
      exact (List.nodup_finRange _).filter _
    have harcs : ∀p,(parts.records.arcs p).Nodup := by
      cases hparts
      intro p
      change ((materializePartition _ _ _).val.arcs p).Nodup
      rw [materializePartition_arcs]
      exact (List.nodup_finRange _).filter _
    let partBlock := buildDependentTable (readActualPartBlock ctx state blocks parts)
    let packing := buildPartitionVertexPacking parts.partition.part parts.records.vertices parts.vertices_mem hvertices
    let input : PartitionAtomInput state.graph parts.partition.size := {
      part := parts.partition.part
      part_surj := fun p => ⟨parts.partition.representative p,parts.partition.representative_part p⟩
      vertices := parts.records.vertices
      arcs := parts.records.arcs
      vertices_mem := parts.vertices_mem
      vertices_nodup := hvertices
      arcs_sound := fun p e he => (parts.arcs_mem p e).mp he
      packing := packing.val }
    exact {
      val := {
        parts := parts
        blocks := blocks
        partBlock := partBlock.val
        partBlock_eq := fun p => by rw [buildDependentTable_val,readActualPartBlock_val]
        input := input
        part_eq := rfl
        vertices_eq := rfl
        arcs_eq := rfl
        complete := fun p e hs ht hn => (parts.arcs_mem p e).mpr ⟨hs,ht,hn⟩
        arcs_nodup := harcs }
      trace := packing.trace++partBlock.trace }

noncomputable def buildStoredActualAtomInput : Comp (StoredActualAtomInput ctx state) :=
  Comp.bind (buildStoredAugmentedBlockPartition state.network)
    (buildStoredActualAtomInputWithBlocks ctx state)

private theorem actualPartVertices_sum_le (parts : StoredOuterParts ctx state.network)
    (nodup : ∀p,(parts.records.vertices p).Nodup) :
    (∑p : Fin parts.partition.size,(parts.records.vertices p).length)≤state.graph.N := by
  let vertices := Sigma fun p : Fin parts.partition.size => Fin (parts.records.vertices p).length
  let unpack : vertices → Fin state.graph.N := fun v => (parts.records.vertices v.1)[v.2.val]
  have hinj : Function.Injective unpack := by
    rintro ⟨p,u⟩ ⟨q,v⟩ he
    have hp := (parts.vertices_mem p _).mp (List.getElem_mem u.isLt)
    have hq := (parts.vertices_mem q _).mp (List.getElem_mem v.isLt)
    have he' : (parts.records.vertices p)[u.val]=(parts.records.vertices q)[v.val] := he
    have hpq : p=q := hp.symm.trans ((congrArg parts.partition.part he').trans hq)
    subst q
    have huv : u=v := Fin.ext ((nodup p).getElem_inj_iff.mp he')
    subst v
    rfl
  simpa only [vertices,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective unpack hinj

 theorem buildStoredActualAtomInputWithBlocks_cost (blocks : StoredAugmentedBlockPartition data) :
    (buildStoredActualAtomInputWithBlocks ctx state blocks).cost≤
      (buildStoredOuterParts ctx state.network).cost+13*state.graph.N := by
  let parts := (buildStoredOuterParts ctx state.network).val
  have hp : ∀nodup : ∀p,(parts.records.vertices p).Nodup,
      (buildPartitionVertexPacking parts.partition.part parts.records.vertices parts.vertices_mem nodup).cost≤8*state.graph.N := by
    intro nodup
    rw [buildPartitionVertexPacking_cost,←List.ofFn_eq_map,List.sum_ofFn]
    change state.graph.N+3*parts.partition.size+4*(∑p : Fin parts.partition.size,(parts.records.vertices p).length)≤8*state.graph.N
    have hs := actualPartVertices_sum_le ctx state parts nodup
    have hk := parts.partition.size_le
    change parts.partition.size≤state.graph.N at hk
    omega
  have ht : (buildDependentTable (readActualPartBlock ctx state blocks parts)).cost≤5*state.graph.N := by
    rw [buildDependentTable_cost]
    simp only [readActualPartBlock_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    have hk := parts.partition.size_le
    change parts.partition.size≤state.graph.N at hk
    omega
  unfold buildStoredActualAtomInputWithBlocks
  rw [Comp.bindWith_cost]
  apply Nat.add_le_add_left
  simp only [Comp.cost,List.length_append]
  exact (Nat.add_le_add (hp _) ht).trans (by omega)

 theorem buildStoredActualAtomInput_cost :
    (buildStoredActualAtomInput ctx state).cost≤
      (buildStoredAugmentedBlockPartition state.network).cost+
      (buildStoredOuterParts ctx state.network).cost+13*state.graph.N := by
  rw [buildStoredActualAtomInput,Comp.bind_cost']
  have hh := buildStoredActualAtomInputWithBlocks_cost ctx state (buildStoredAugmentedBlockPartition state.network).val
  omega

theorem StoredActualAtomInput.partBlock_of_mem (out : StoredActualAtomInput ctx state)
    (p : Fin out.parts.partition.size) (v : Fin state.graph.N) (hv : out.input.part v=p) :
    out.blocks.stateBlock v=out.partBlock p := by
  rw [out.part_eq] at hv
  rw [out.partBlock_eq]
  have hs := (out.parts.partition.same_iff v (out.parts.partition.representative p)).mp
    (hv.trans (out.parts.partition.representative_part p).symm)
  have hb := (sameOuterPart_invariants D cert hmst ctx hs).2.2
  have hb' : AugInSameBlock D cert hmst (data.index.symm v)
      (data.index.symm (out.parts.partition.representative p)) := by
    simpa only [Equiv.symm_apply_apply] using hb
  have h := (out.blocks.same_iff _ _).mpr hb'
  simpa only [Equiv.apply_symm_apply] using h

end SSSP.Outer
