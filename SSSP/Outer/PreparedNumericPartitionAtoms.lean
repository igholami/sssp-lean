import SSSP.Outer.StoredNumericPartitionAtoms

/-! Retain the executed part-input cache beside the actual atom metadata so
numeric event adapters and hierarchy assembly consume the identical IDs. -/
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

structure PreparedNumericPartitionAtoms where
  input : StoredActualAtomInput grid.paperCtx prep.radial.state
  sameBlocks : input.blocks=stars.blocks
  atoms : PartitionAtomData prep.radial.state.graph
  atoms_eq : atoms=(buildStoredNumericAtomProvider grid input sameBlocks).val
  partData : StoredNumericPartData grid
  input_eq : input=partData.toActualAtomInput

noncomputable def buildPreparedNumericPartitionAtoms : Comp (PreparedNumericPartitionAtoms grid) :=
  Comp.bindWith (buildStoredNumericPartData grid) fun partData equality =>
    let input := partData.toActualAtomInput
    let sameBlocks : input.blocks=stars.blocks := rfl
    let atoms := buildStoredNumericAtomProvider grid input sameBlocks
    ⟨⟨input,sameBlocks,atoms.val,rfl,partData,rfl⟩,atoms.trace⟩

 theorem buildPreparedNumericPartitionAtoms_cost :
    ((buildPreparedNumericPartitionAtoms grid).cost : ℝ)≤
      2340*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) := by
  have hi := buildStoredNumericActualAtomInput_cost grid
  have ha := buildStoredNumericAtomProvider_cost grid (buildStoredNumericActualAtomInput grid).val
    (buildStoredNumericActualAtomInput_blocks grid)
  rw [buildPreparedNumericPartitionAtoms,Comp.bindWith_cost,Nat.cast_add]
  change ((buildStoredNumericActualAtomInput grid).cost : ℝ)+
    ((buildStoredNumericAtomProvider grid (buildStoredNumericActualAtomInput grid).val
      (buildStoredNumericActualAtomInput_blocks grid)).cost : ℝ)≤_
  change ((buildStoredNumericAtomProvider grid (buildStoredNumericActualAtomInput grid).val
    (buildStoredNumericActualAtomInput_blocks grid)).cost : ℝ)≤
      2110*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) at ha
  nlinarith

@[simp] theorem PreparedNumericPartitionAtoms.numParts (out : PreparedNumericPartitionAtoms grid) :
    out.atoms.numParts=out.input.parts.partition.size := by rw [out.atoms_eq];rfl

 theorem PreparedNumericPartitionAtoms.partOf_cast (out : PreparedNumericPartitionAtoms grid) :
    (fun v =>Fin.cast out.numParts (out.atoms.partOf v))=out.input.input.part := by
  cases out with
  | mk input sameBlocks atoms equality partData inputEq =>
      subst atoms
      funext v
      apply Fin.ext
      rfl

 theorem PreparedNumericPartitionAtoms.same_iff (out : PreparedNumericPartitionAtoms grid) (u v : Fin prep.special.size) :
    out.atoms.partOf u=out.atoms.partOf v ↔ SameOuterPart D cert hmst grid.paperCtx
      (outerStateEquiv D cert hmst (prep.special.index.symm u))
      (outerStateEquiv D cert hmst (prep.special.index.symm v)) := by
  have partsEq : out.atoms.partOf u=out.atoms.partOf v ↔ out.input.input.part u=out.input.input.part v := by
    rw [←congrFun out.partOf_cast u,←congrFun out.partOf_cast v]
    exact (Fin.cast_injective out.numParts).eq_iff.symm
  rw [partsEq,out.input.part_eq]
  exact out.input.parts.partition.same_iff u v

 theorem PreparedNumericPartitionAtoms.isAtom_cast (out : PreparedNumericPartitionAtoms grid)
    (p : Fin out.atoms.numParts) : out.atoms.isAtom p=true ↔
      2≤(out.input.input.packing.inverse (Fin.cast out.numParts p)).size := by
  cases out with
  | mk input sameBlocks atoms equality partData inputEq =>
      subst atoms
      exact buildStoredNumericAtomProvider_isAtom grid input sameBlocks p

 theorem PreparedNumericPartitionAtoms.cutoff (out : PreparedNumericPartitionAtoms grid)
    (p : Fin out.atoms.numParts) (hp : out.atoms.isAtom p=true) :
    out.atoms.atomCutoff p hp=outerAtomCutoff D cert hmst grid.paperCtx
      (out.input.canonicalPart (Fin.cast out.numParts p))
      ((out.input.isAtom_iff _).mp ((PreparedNumericPartitionAtoms.isAtom_cast grid out p).mp hp)) := by
  cases out with
  | mk input sameBlocks atoms equality partData inputEq =>
      subst atoms
      exact buildStoredNumericAtomProvider_cutoff grid input sameBlocks p hp

 theorem PreparedNumericPartitionAtoms.atoms_lt (out : PreparedNumericPartitionAtoms grid)
    (p : Fin out.atoms.numParts) (hp : out.atoms.isAtom p=true) :
    (out.atoms.atom p hp).graph.n<b := by
  cases out with
  | mk input sameBlocks atoms equality partData inputEq =>
      subst atoms
      exact buildStoredNumericAtomProvider_atoms_lt grid input sameBlocks p hp

 theorem buildPreparedNumericPartitionAtoms_cost_physical
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)
    {actualStars : PreparedNumericOuterStars
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val}
    {actualColumns : StoredNumericGridTables
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val actualStars}
    {actualBase : StoredNumericBaseWitnesses
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val actualStars}
    (actualGrid : StoredNumericGridPreparation actualColumns actualBase) :
    ((buildPreparedNumericPartitionAtoms actualGrid).cost : ℝ)≤40000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let actualPrep := (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val
  have h := buildPreparedNumericPartitionAtoms_cost actualGrid
  have hn := actualPrep.special.size_le
  have hm := buildStoredOuterGraphPreparation_network_size (hmst:=hmst) (tables:=tables) tree coordinate hc
  have hnR : (actualPrep.special.size : ℝ)≤6*(G.n : ℝ) := by exact_mod_cast hn
  have hmR : (actualPrep.radial.state.network.arcs.size : ℝ)≤8*(G.m : ℝ)+9*(G.n : ℝ) := by exact_mod_cast hm
  have ht : tau actualPrep.special.size≤2*tau G.n := (tau_mono hn).trans (tau_six_mul_le G.n)
  have hprod : (actualPrep.special.size : ℝ)*tau actualPrep.special.size≤12*(G.n : ℝ)*tau G.n := by
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg actualPrep.special.size : (0:ℝ)≤_)
    have h2 := mul_le_mul_of_nonneg_right hnR (mul_nonneg (by norm_num : (0:ℝ)≤2) (tau_pos G.n).le)
    nlinarith
  have hτ := tau_ge_two G.n
  have hn0 : (0:ℝ)≤G.n := Nat.cast_nonneg _
  have hm0 : (0:ℝ)≤G.m := Nat.cast_nonneg _
  change ((buildPreparedNumericPartitionAtoms actualGrid).cost : ℝ)≤
    2340*((actualPrep.radial.state.network.arcs.size : ℝ)+(actualPrep.special.size : ℝ)*tau actualPrep.special.size) at h
  nlinarith
end SSSP.Outer
