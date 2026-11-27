import SSSP.Outer.OuterGlobalFiberRelation

/-! A retained global fiber containing an ordinary block state contains only
ordinary states of that same block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

theorem outerGlobal_same_terminal_ordinary
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (y : AugState D cert hmst)
    (same : terminals.stateTerminal (index (.ord ox))=terminals.stateTerminal (index y)) :
    ∃oy,y=.ord oy ∧ (outerRadialParams D cert hmst).blockOf oy=B := by
  have h := outerGlobalTerminals_same_coarse terminals same
  simp only [Equiv.symm_apply_apply] at h
  rcases h with h|⟨C,oa,ob,hns,hal,ha,hb,haC,hbC⟩
  · obtain ⟨oy,hy,hyB⟩ := sameOuterPart_ordinary_block (mkOuterGridCtxOf D cert hmst p.inputs) h
      B ox (Equiv.symm_apply_apply _ _) hxB
    exact ⟨oy,by simpa only [Equiv.symm_apply_apply] using hy,hyB⟩
  · simp only [Equiv.symm_apply_apply,AugState.ord.injEq] at ha hb
    subst oa
    exact ⟨ob,hb,hbC.trans (haC.symm.trans hxB)⟩

end SSSP.Outer
