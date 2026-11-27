import SSSP.Outer.OuterGlobalFiberRelation

/-! Distinct actual part IDs share a global terminal only inside one retained
unaligned ordinary block. Representatives are the computed part arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerGlobal_parts_same_or_unaligned (u v : Fin parts.size)
    (same : terminals.partition.part u=terminals.partition.part v) :
    u=v ∨ ∃(B : Fin (outerRadialParams D cert hmst).numBlocks)
      (ox oy : StateVertex (outerRadialParams D cert hmst)),
      2≤blockSize (outerRadialParams D cert hmst) B ∧ p.inputs.aligned B=false ∧
      parts.part (index (.ord ox))=u ∧ parts.part (index (.ord oy))=v ∧
      (outerRadialParams D cert hmst).blockOf ox=B ∧ (outerRadialParams D cert hmst).blockOf oy=B := by
  let x := index.symm (parts.representative u)
  let y := index.symm (parts.representative v)
  have hids : terminals.stateTerminal (index x)=terminals.stateTerminal (index y) := by
    simpa only [OuterGlobalTerminals.stateTerminal,x,y,Equiv.apply_symm_apply,parts.representative_part] using same
  have h := outerGlobalTerminals_same_coarse terminals hids
  simp only [Equiv.symm_apply_apply] at h
  rcases h with h|⟨B,ox,oy,hns,hal,hx,hy,hxB,hyB⟩
  · left
    have hp := (parts.same_iff (parts.representative u) (parts.representative v)).mpr h
    simpa only [parts.representative_part] using hp
  · right
    simp only [Equiv.symm_apply_apply] at hx hy
    have hfalse : p.inputs.aligned B=false := by
      change ¬p.inputs.aligned B=true at hal
      exact Bool.eq_false_iff.mpr hal
    refine ⟨B,ox,oy,hns,hfalse,?_,?_,hxB,hyB⟩
    · rw [←hx]
      change parts.part (index (index.symm (parts.representative u)))=u
      rw [Equiv.apply_symm_apply,parts.representative_part]
    · rw [←hy]
      change parts.part (index (index.symm (parts.representative v)))=v
      rw [Equiv.apply_symm_apply,parts.representative_part]

end SSSP.Outer
