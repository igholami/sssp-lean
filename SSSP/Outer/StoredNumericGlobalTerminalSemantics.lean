import SSSP.Outer.StoredNumericGlobalTerminals

/-! The executed contraction identifies exactly the parts within one unaligned
returned block. This characterization is independent of MST tie choices. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

def numericUnalignedPartRelated (a b : Fin parts.components.size) : Prop :=
  a=b ∨ (parts.partBlock a=parts.partBlock b ∧ prelude.alignment.alignment.aligned (parts.partBlock a)=false)

 theorem numericUnalignedPartRelated_symm {a b : Fin parts.components.size}
    (h : numericUnalignedPartRelated prelude parts a b) : numericUnalignedPartRelated prelude parts b a := by
  rcases h with rfl|⟨same,hal⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨same.symm,same ▸ hal⟩

 theorem numericUnalignedPartRelated_trans {a b c : Fin parts.components.size}
    (hab : numericUnalignedPartRelated prelude parts a b) (hbc : numericUnalignedPartRelated prelude parts b c) :
    numericUnalignedPartRelated prelude parts a c := by
  rcases hab with rfl|⟨hab,hal⟩
  · exact hbc
  rcases hbc with rfl|⟨hbc,_⟩
  · exact Or.inr ⟨hab,hal⟩
  · exact Or.inr ⟨hab.trans hbc,hal⟩

namespace StoredNumericGlobalTerminals
variable {prelude parts} (out : StoredNumericGlobalTerminals prelude parts)

 theorem edge_coarse {a b : Fin parts.components.size} (hm : (a,b)∈out.edges) :
    numericUnalignedPartRelated prelude parts a b := by
  rw [out.edges_eq,readNumericGlobalPartEdges_val,List.mem_flatMap] at hm
  obtain ⟨B,hB,hm⟩ := hm
  split at hm
  · simp only [List.not_mem_nil] at hm
  · rename_i hal
    have hal : prelude.alignment.alignment.aligned B=false := Bool.eq_false_iff.mpr hal
    rw [readNumericGlobalBlockEdges_val,List.mem_map] at hm
    obtain ⟨e,he,hpair⟩ := hm
    have ha := congrArg Prod.fst hpair
    have hb := congrArg Prod.snd hpair
    change parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.u e))=a at ha
    change parts.components.part ((stars.trees B).data.state ((stars.trees B).data.graph.v e))=b at hb
    have partBlock : ∀i : Fin (stars.trees B).data.graph.n,
        parts.partBlock (parts.components.part ((stars.trees B).data.state i))=B := by
      intro i
      have hh := StoredNumericPartData.partBlock_of_mem prelude parts
        (parts.components.part ((stars.trees B).data.state i)) ((stars.trees B).data.state i)
        (by rw [parts.part_eq])
      have hi : stars.blocks.stateBlock ((stars.trees B).data.state i)=B := by
        rw [←stars.source.part_eq]
        exact (stars.trees B).data.state_part i
      exact hh.symm.trans hi
    have hpa : parts.partBlock a=B := by rw [←ha];exact partBlock _
    have hpb : parts.partBlock b=B := by rw [←hb];exact partBlock _
    exact Or.inr ⟨hpa.trans hpb.symm,hpa.symm ▸ hal⟩

 theorem same_iff_coarse (a b : Fin parts.components.size) :
    out.partition.part a=out.partition.part b ↔ numericUnalignedPartRelated prelude parts a b := by
  constructor
  · intro same
    have h := (out.partition.same_iff a b).mp same
    clear same
    induction h with
    | rel a b hab =>
      obtain ⟨pair,hm,he⟩ := List.mem_map.mp hab
      obtain ⟨rfl,rfl⟩ := UFOp.union.inj he
      exact out.edge_coarse hm
    | refl a => exact Or.inl rfl
    | symm a b hab ih => exact numericUnalignedPartRelated_symm prelude parts ih
    | trans a b c hab hbc ih₁ ih₂ => exact numericUnalignedPartRelated_trans prelude parts ih₁ ih₂
  · rintro (rfl|⟨same,hal⟩)
    · rfl
    let B := parts.partBlock a
    let tree := stars.trees B
    have ha : stars.source.input.part (parts.components.representative a)=B := by
      rw [stars.source.part_eq]
      exact (parts.partBlock_eq a).symm
    have hb : stars.source.input.part (parts.components.representative b)=B := by
      rw [stars.source.part_eq]
      exact (parts.partBlock_eq b).symm.trans same.symm
    let i := tree.data.stateEquiv ⟨parts.components.representative a,ha⟩
    let j := tree.data.stateEquiv ⟨parts.components.representative b,hb⟩
    have hi : tree.data.state i=parts.components.representative a := tree.data.state_stateEquiv _
    have hj : tree.data.state j=parts.components.representative b := tree.data.state_stateEquiv _
    have hh := out.unaligned_block B hal i j
    change out.partition.part (parts.components.part (tree.data.state i))=
      out.partition.part (parts.components.part (tree.data.state j)) at hh
    rw [hi,hj,parts.components.representative_part,parts.components.representative_part] at hh
    exact hh
end StoredNumericGlobalTerminals
end SSSP.Outer
