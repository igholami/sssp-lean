import SSSP.Outer.StoredNumericGridView
import SSSP.Outer.StoredActualAtomThreshold

/-! The actual atom provider reads its cutoff through retained part-to-block
and block-to-cutoff caches. All canonical block identifications are confined
to erased correctness proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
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
  (input : StoredActualAtomInput grid.paperCtx prep.radial.state)
  (sameBlocks : input.blocks=stars.blocks)

private theorem castStoredBlockId
    {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
    {data : StoredAugmentedStatePacking D cert hmst ordinary}
    (a b : StoredAugmentedBlockPartition data) (h : a=b) (v : Fin data.size) :
    Fin.cast (congrArg StoredAugmentedBlockPartition.size h) (a.stateBlock v)=b.stateBlock v := by
  cases h
  rfl

noncomputable def readStoredNumericAtomCutoff (p : Fin input.parts.partition.size) : Comp ℝ :=
  Comp.bind (Comp.emit .arrayRead (input.partBlock p)) fun B =>
    Comp.emit .arrayRead (grid.cutoff (Fin.cast (congrArg StoredAugmentedBlockPartition.size sameBlocks) B))

@[simp] theorem readStoredNumericAtomCutoff_val (p : Fin input.parts.partition.size) :
    (readStoredNumericAtomCutoff grid input sameBlocks p).val=
      grid.cutoff (Fin.cast (congrArg StoredAugmentedBlockPartition.size sameBlocks) (input.partBlock p)) := rfl
@[simp] theorem readStoredNumericAtomCutoff_cost (p : Fin input.parts.partition.size) :
    (readStoredNumericAtomCutoff grid input sameBlocks p).cost=2 := rfl

 theorem readStoredNumericAtomCutoff_correct (p : Fin input.parts.partition.size)
    (hp : 2≤(input.input.packing.inverse p).size) :
    (readStoredNumericAtomCutoff grid input sameBlocks p).val=
      outerAtomCutoff D cert hmst grid.paperCtx (input.canonicalPart p) ((input.isAtom_iff p).mp hp) := by
  let v := input.parts.partition.representative p
  let cp := input.canonicalPart p
  let hp' := (input.isAtom_iff p).mp hp
  let B := outerAtomBlock D cert hmst grid.paperCtx cp hp'
  have hv : input.input.part v=p := by
    rw [input.part_eq]
    exact input.parts.partition.representative_part p
  have hv' : outerPartOf D cert hmst grid.paperCtx (input.canonicalState v)=cp := by
    rw [←input.canonicalPart_of_state,hv]
  obtain ⟨z,hz,hzB⟩ := (outerAtomBlock_spec D cert hmst grid.paperCtx cp hp').2.1 _ hv'
  change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (prep.special.index.symm v))=.ord z at hz
  rw [Equiv.symm_apply_apply] at hz
  have hvz : v=prep.special.index (.ord z) := by
    have hh := congrArg prep.special.index hz
    simpa only [Equiv.apply_symm_apply] using hh
  have hblock : Fin.cast (congrArg StoredAugmentedBlockPartition.size sameBlocks) (input.partBlock p)=
      stars.blocks.stateBlock v := by
    rw [input.partBlock_eq]
    exact castStoredBlockId input.blocks stars.blocks sameBlocks v
  rw [readStoredNumericAtomCutoff_val]
  change grid.cutoff _=grid.paperCtx.blkCutoff B
  rw [grid.paperCtx_cutoff]
  apply congrArg grid.cutoff
  rw [hblock,hvz]
  exact (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) z).symm.trans
    (grid.paperBlock_eq B z hzB).symm

noncomputable def buildStoredNumericAtomProvider : Comp (PartitionAtomData prep.radial.state.graph) :=
  input.buildActualPartitionAtomData (readStoredNumericAtomCutoff grid input sameBlocks)
    (readStoredNumericAtomCutoff_correct grid input sameBlocks)

 theorem buildStoredNumericAtomProvider_cost :
    ((buildStoredNumericAtomProvider grid input sameBlocks).cost : ℝ)≤
      2110*((prep.radial.state.graph.M : ℝ)+(prep.radial.state.graph.N : ℝ)*tau prep.radial.state.graph.N) := by
  have h := input.buildActualPartitionAtomData_cost (readStoredNumericAtomCutoff grid input sameBlocks)
    (readStoredNumericAtomCutoff_correct grid input sameBlocks)
  have hc : (buildDependentTable (readStoredNumericAtomCutoff grid input sameBlocks)).cost=4*input.parts.partition.size := by
    rw [buildDependentTable_cost]
    simp only [readStoredNumericAtomCutoff_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  rw [hc] at h
  have hn := input.input.partCount_le
  have hnR : (input.parts.partition.size : ℝ)≤(prep.radial.state.graph.N : ℝ) := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left (tau_ge_two prep.radial.state.graph.N)
    (Nat.cast_nonneg prep.radial.state.graph.N : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤prep.radial.state.graph.M := Nat.cast_nonneg _
  change ((buildStoredNumericAtomProvider grid input sameBlocks).cost : ℝ)≤_ at h
  push_cast at h
  nlinarith
@[simp] theorem buildStoredNumericAtomProvider_numParts :
    (buildStoredNumericAtomProvider grid input sameBlocks).val.numParts=input.parts.partition.size := rfl
@[simp] theorem buildStoredNumericAtomProvider_partOf :
    (buildStoredNumericAtomProvider grid input sameBlocks).val.partOf=input.input.part := rfl

 theorem buildStoredNumericAtomProvider_isAtom (p : Fin input.parts.partition.size) :
    (buildStoredNumericAtomProvider grid input sameBlocks).val.isAtom p=true ↔
      2≤(input.input.packing.inverse p).size := by
  let reader := readStoredNumericAtomCutoff grid input sameBlocks
  let certificate := input.thresholdCertificate (buildDependentTable reader).val
    (fun p hp =>by rw [buildDependentTable_val];exact readStoredNumericAtomCutoff_correct grid input sameBlocks p hp)
  let cache := (input.input.buildAtomCache reader certificate).val
  change cache.flags p=true ↔ _
  rw [cache.flags_eq,decide_eq_true_eq]

 theorem buildStoredNumericAtomProvider_cutoff (p : Fin input.parts.partition.size)
    (hp : (buildStoredNumericAtomProvider grid input sameBlocks).val.isAtom p=true) :
    (buildStoredNumericAtomProvider grid input sameBlocks).val.atomCutoff p hp=
      outerAtomCutoff D cert hmst grid.paperCtx (input.canonicalPart p)
        ((input.isAtom_iff p).mp ((buildStoredNumericAtomProvider_isAtom grid input sameBlocks p).mp hp)) := by
  let reader := readStoredNumericAtomCutoff grid input sameBlocks
  let certificate := input.thresholdCertificate (buildDependentTable reader).val
    (fun p hp =>by rw [buildDependentTable_val];exact readStoredNumericAtomCutoff_correct grid input sameBlocks p hp)
  let cache := (input.input.buildAtomCache reader certificate).val
  change cache.cutoffs p=_
  exact (cache.cutoffs_eq p).trans (readStoredNumericAtomCutoff_correct grid input sameBlocks p
    ((buildStoredNumericAtomProvider_isAtom grid input sameBlocks p).mp hp))

 theorem buildStoredNumericAtomProvider_atomSize (p : Fin input.parts.partition.size)
    (hp : (buildStoredNumericAtomProvider grid input sameBlocks).val.isAtom p=true) :
    ((buildStoredNumericAtomProvider grid input sameBlocks).val.atom p hp).graph.n=
      (input.input.packing.inverse p).size := by
  let reader := readStoredNumericAtomCutoff grid input sameBlocks
  let certificate := input.thresholdCertificate (buildDependentTable reader).val
    (fun p hp =>by rw [buildDependentTable_val];exact readStoredNumericAtomCutoff_correct grid input sameBlocks p hp)
  let cache := (input.input.buildAtomCache reader certificate).val
  change (cache.prepared p hp).atom.graph.n=_
  exact (cache.prepared p hp).n_eq

 theorem buildStoredNumericAtomProvider_atoms_lt (p : Fin input.parts.partition.size)
    (hp : (buildStoredNumericAtomProvider grid input sameBlocks).val.isAtom p=true) :
    ((buildStoredNumericAtomProvider grid input sameBlocks).val.atom p hp).graph.n<b := by
  rw [buildStoredNumericAtomProvider_atomSize]
  exact input.atomSize_lt p ((buildStoredNumericAtomProvider_isAtom grid input sameBlocks p).mp hp)

end SSSP.Outer
