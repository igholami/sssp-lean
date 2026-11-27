import SSSP.Outer.OuterGlobalActiveFibers

/-! Part fibers are connected at every threshold at least their actual block
cutoff, including the cutoff itself. This is the inner-stream lifting rule. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

theorem sameOuterPart_cutoff_join (ctx : OuterGridCtx D cert hmst)
    {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (W : ℝ) (hcut : ctx.blkCutoff B≤W)
    (y : AugState D cert hmst)
    (same : SameOuterPart D cert hmst ctx (outerStateEquiv D cert hmst (.ord ox))
      (outerStateEquiv D cert hmst y)) :
    (∃oy,y=.ord oy ∧ (outerRadialParams D cert hmst).blockOf oy=B) ∧
      OuterJoinConnected D cert hmst (fun w => w<W) (.ord ox) y := by
  rcases same with heq|⟨C,oa,ob,hns,ha,hb,haC,hbC,path⟩
  · have he : (.ord ox : AugState D cert hmst)=y := (outerStateEquiv D cert hmst).injective heq
    subst y
    exact ⟨⟨ox,rfl,hxB⟩,Relation.ReflTransGen.refl⟩
  · simp only [Equiv.symm_apply_apply,AugState.ord.injEq] at ha hb
    subst oa
    have hCB : C=B := haC.symm.trans hxB
    have hc : ctx.blkCutoff C≤W := by rw [hCB];exact hcut
    refine ⟨⟨ob,hb,by rw [←hCB];exact hbC⟩,?_⟩
    rw [hb]
    exact outerJoinConnected_mono D cert hmst (fun w hw => hw.trans_le hc) path

end SSSP.Outer
