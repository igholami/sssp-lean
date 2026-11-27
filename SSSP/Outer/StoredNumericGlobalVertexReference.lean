import SSSP.Outer.StoredNumericGlobalTerminalReference
import SSSP.Outer.StoredNumericGlobalOriginals

/-! Proof-only correspondence of global union IDs, extended by the unchanged
physical auxiliary-owner IDs. No runtime relabeling array is computed here. -/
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
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  (actual : StoredNumericGlobalTerminals prelude parts)
  (paper : OuterGlobalTerminals prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts))

noncomputable def numericGlobalVertexEquiv : Fin (actual.partition.size+G.n)≃Fin (paper.partition.size+G.n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (numericGlobalTerminalIdEquiv actual paper) (Equiv.refl (Fin G.n))).trans finSumFinEquiv)

 theorem numericGlobalVertexEquiv_cast (p : Fin actual.partition.size) :
    numericGlobalVertexEquiv actual paper (Fin.castAdd G.n p)=
      Fin.castAdd G.n (numericGlobalTerminalIdEquiv actual paper p) := by
  have hs : finSumFinEquiv.symm (Fin.castAdd G.n p)=(Sum.inl p : Fin actual.partition.size⊕Fin G.n) := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp [numericGlobalVertexEquiv,hs]

 theorem numericGlobalVertexEquiv_aux (v : Fin G.n) :
    numericGlobalVertexEquiv actual paper (Fin.natAdd actual.partition.size v)=Fin.natAdd paper.partition.size v := by
  have hs : finSumFinEquiv.symm (Fin.natAdd actual.partition.size v)=
      (Sum.inr v : Fin actual.partition.size⊕Fin G.n) := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp [numericGlobalVertexEquiv,hs]

 theorem numericGlobalVertexEquiv_part (p : Fin parts.components.size) :
    numericGlobalVertexEquiv actual paper (Fin.castAdd G.n (actual.partition.part p))=
      Fin.castAdd G.n (paper.partition.part p) := by
  rw [numericGlobalVertexEquiv_cast,numericGlobalTerminalIdEquiv_part]

 theorem numericGlobalVertexEquiv_endpoint (v : Fin (prep.special.size+G.n)) :
    numericGlobalVertexEquiv actual paper (numericTerminalEndpoint actual v)=outerTerminalEndpoint paper v := by
  unfold numericTerminalEndpoint outerTerminalEndpoint
  split
  · rename_i hv
    change numericGlobalVertexEquiv actual paper (Fin.castAdd G.n (actual.partition.part (parts.components.part ⟨v.val,hv⟩)))=
      Fin.castAdd G.n (paper.partition.part (parts.components.part ⟨v.val,hv⟩))
    exact numericGlobalVertexEquiv_part actual paper _
  · exact numericGlobalVertexEquiv_aux actual paper _

 theorem numericGlobalVertexEquiv_relabel (r : WeightedMergeRecord (prep.special.size+G.n)) :
    relabelNumericRecord (numericGlobalVertexEquiv actual paper)
      (relabelNumericRecord (numericTerminalEndpoint actual) r)=
      relabelNumericRecord (outerTerminalEndpoint paper) r := by
  simp only [relabelNumericRecord,numericGlobalVertexEquiv_endpoint]

end SSSP.Outer
