import SSSP.Outer.StoredNumericPartEdges
import SSSP.Local.StoredPartitionAtomCounts

/-! Materialize the actual numeric UF parts: state members, internal arc IDs,
one shared local-vertex index and a retained part-to-augmented-block cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base)

noncomputable def readNumericPartBlock
    (parts : DenseComponentPartition (buildStoredNumericPartEdges grid).val) (p : Fin parts.size) :
    Comp (Fin stars.blocks.size) :=
  Comp.bind (Comp.emit .arrayRead (parts.representative p)) fun representative =>
    Comp.emit .arrayRead (stars.blocks.stateBlock representative)

@[simp] theorem readNumericPartBlock_val
    (parts : DenseComponentPartition (buildStoredNumericPartEdges grid).val) (p : Fin parts.size) :
    (readNumericPartBlock grid parts p).val=stars.blocks.stateBlock (parts.representative p) := rfl
@[simp] theorem readNumericPartBlock_cost
    (parts : DenseComponentPartition (buildStoredNumericPartEdges grid).val) (p : Fin parts.size) :
    (readNumericPartBlock grid parts p).cost=2 := rfl

structure StoredNumericPartData where
  components : DenseComponentPartition (buildStoredNumericPartEdges grid).val
  records : MaterializedPartition prep.special.size prep.radial.state.graph.M components.size
  input : PartitionAtomInput prep.radial.state.graph components.size
  part_eq : input.part=components.part
  vertices_eq : input.vertices=records.vertices
  arcs_eq : input.arcs=records.arcs
  partBlock : Fin components.size → Fin stars.blocks.size
  partBlock_eq : ∀p,partBlock p=stars.blocks.stateBlock (components.representative p)
  complete : ∀p e,input.part (prep.radial.state.graph.src e)=p → input.part (prep.radial.state.graph.dst e)=p →
    prep.radial.state.graph.src e≠prep.radial.state.graph.dst e → e∈input.arcs p
  arcs_nodup : ∀p,(input.arcs p).Nodup

noncomputable def buildStoredNumericPartData : Comp (StoredNumericPartData grid) := by
  let components := buildStoredNumericPartComponents grid
  let records := materializePartition prep.radial.state.graph.src prep.radial.state.graph.dst components.val.part
  have hm : ∀p v,v∈records.val.vertices p ↔ components.val.part v=p :=
    materializePartition_mem_vertices _ _ _
  have hv : ∀p,(records.val.vertices p).Nodup := by
    intro p
    rw [materializePartition_vertices]
    exact (List.nodup_finRange _).filter _
  have ha : ∀p,(records.val.arcs p).Nodup := by
    intro p
    rw [materializePartition_arcs]
    exact (List.nodup_finRange _).filter _
  let packing := buildPartitionVertexPacking components.val.part records.val.vertices hm hv
  let block := buildDependentTable (readNumericPartBlock grid components.val)
  let input : PartitionAtomInput prep.radial.state.graph components.val.size := {
    part := components.val.part
    part_surj := fun p =>⟨components.val.representative p,components.val.representative_part p⟩
    vertices := records.val.vertices
    arcs := records.val.arcs
    vertices_mem := hm
    vertices_nodup := hv
    arcs_sound := fun p e he => (materializePartition_mem_arcs _ _ _ p e).mp he
    packing := packing.val }
  exact {
    val := ⟨components.val,records.val,input,rfl,rfl,rfl,block.val,
      (fun p =>by rw [buildDependentTable_val,readNumericPartBlock_val]),
      (fun p e hs ht hn =>(materializePartition_mem_arcs _ _ _ p e).mpr ⟨hs,ht,hn⟩),ha⟩
    trace := components.trace++records.trace++packing.trace++block.trace }

 theorem StoredNumericPartData.partBlock_of_mem (out : StoredNumericPartData grid)
    (p : Fin out.components.size) (v : Fin prep.special.size) (hv : out.input.part v=p) :
    stars.blocks.stateBlock v=out.partBlock p := by
  rw [out.partBlock_eq]
  apply numericPartUnion_preserves_block grid
  apply (out.components.same_iff _ _).mp
  rw [←out.part_eq,hv,out.part_eq,out.components.representative_part]

 theorem buildStoredNumericPartData_cost :
    ((buildStoredNumericPartData grid).cost : ℝ)≤
      230*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) := by
  let components := buildStoredNumericPartComponents grid
  let records := materializePartition prep.radial.state.graph.src prep.radial.state.graph.dst components.val.part
  have hm : ∀p v,v∈records.val.vertices p ↔ components.val.part v=p := materializePartition_mem_vertices _ _ _
  have hv : ∀p,(records.val.vertices p).Nodup := by
    intro p
    rw [materializePartition_vertices]
    exact (List.nodup_finRange _).filter _
  let packing := buildPartitionVertexPacking components.val.part records.val.vertices hm hv
  let block := buildDependentTable (readNumericPartBlock grid components.val)
  have hcomponents := buildStoredNumericPartComponents_cost grid
  have hr := materializePartition_cost prep.radial.state.graph.src prep.radial.state.graph.dst components.val.part
  have hp := buildPartitionVertexPacking_cost components.val.part records.val.vertices hm hv
  have hsum : (∑p : Fin components.val.size,(records.val.vertices p).length)=prep.special.size := by
    simp only [records,materializePartition_vertices]
    have hh := bucket_sum_length components.val.part id (List.finRange prep.special.size)
    simp only [List.length_map,List.length_finRange] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
  rw [←List.ofFn_eq_map,List.sum_ofFn,hsum] at hp
  have hk : components.val.size≤prep.special.size := components.val.size_le
  have hp' : packing.cost≤8*prep.special.size := by
    change packing.cost=prep.special.size+3*components.val.size+4*prep.special.size at hp
    omega
  have hb : block.cost=4*components.val.size := by
    rw [buildDependentTable_cost]
    simp only [readNumericPartBlock_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hrows : records.cost+packing.cost+block.cost≤18*prep.special.size+14*prep.radial.state.graph.M := by
    change records.cost≤2*components.val.size+4*prep.special.size+14*prep.radial.state.graph.M at hr
    omega
  have total : (buildStoredNumericPartData grid).cost=components.cost+records.cost+packing.cost+block.cost := by
    simp only [buildStoredNumericPartData,Comp.cost,List.length_append]
    rfl
  have totalR : ((buildStoredNumericPartData grid).cost : ℝ)=
      (components.cost : ℝ)+(records.cost : ℝ)+(packing.cost : ℝ)+(block.cost : ℝ) := by exact_mod_cast total
  have hrowsR : (records.cost : ℝ)+(packing.cost : ℝ)+(block.cost : ℝ)≤
      18*(prep.special.size : ℝ)+14*(prep.radial.state.graph.M : ℝ) := by exact_mod_cast hrows
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two prep.special.size) (Nat.cast_nonneg prep.special.size : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤prep.radial.state.graph.M := Nat.cast_nonneg _
  rw [totalR]
  change (components.cost : ℝ)≤_ at hcomponents
  nlinarith
end SSSP.Outer
