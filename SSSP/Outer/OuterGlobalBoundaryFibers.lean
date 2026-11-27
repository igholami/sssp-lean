import SSSP.Outer.OuterGlobalActiveFibers

/-! At a global base H, fibers active below 2H are already connected below H.
Aligned cutoffs are grid members; unaligned blocks lie below their first class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

private theorem gridBase_le_of_lt_double (grid : DoublingGrid) (k i : Fin grid.len)
    (h : grid.base k<2*grid.base i) : grid.base k≤grid.base i := by
  have hki : k.val ≤ i.val := by
    by_contra hn
    have hik : i.val<k.val := by omega
    have hg := grid.base_strictMono hik
    linarith
  rcases eq_or_lt_of_le hki with he|hlt
  · rw [show k=i from Fin.ext he]
  · have hh := grid.base_strictMono hlt
    linarith [grid.base_pos k]

theorem outerActive_block_lower_boundary (ctx : OuterGridCtx D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (i : Fin ctx.globGrid.len)
    (active : IsOuterGlobActive D cert hmst ctx (2*ctx.globGrid.base i) (.ord ox)) :
    ctx.blkCutoff B≤ctx.globGrid.base i ∧
      (¬ctx.blkAligned B → ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e<ctx.globGrid.base i) := by
  by_cases aligned : ctx.blkAligned B
  · have hcut : ctx.blkCutoff B<2*ctx.globGrid.base i := by
      rcases active with htheta|⟨oy,he,hal,hcut⟩
      · obtain ⟨th,hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (htheta.trans (WithTop.coe_lt_top _)))
        have hth' : augTheta D cert hmst (.ord ox)=(th : WithTop ℝ) := hth.symm
        have hthW : th<2*ctx.globGrid.base i := by simpa only [hth',WithTop.coe_lt_coe] using htheta
        have hlo := outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hxB hth'
        exact (le_of_not_gt hlo).trans_lt hthW
      · have heq : ox=oy := AugState.ord.inj he
        subst oy
        simpa only [hxB] using hcut
    obtain ⟨k,hk,_⟩ := ctx.blkCutoff_aligned B aligned
    rw [hk] at hcut ⊢
    exact ⟨gridBase_le_of_lt_double ctx.globGrid k i hcut,fun h => False.elim (h aligned)⟩
  · have htheta := outerActive_ordinary_theta ctx B ox hxB aligned (2*ctx.globGrid.base i) active
    have hatt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr
      ⟨ox,hxB,htheta.trans (WithTop.coe_lt_top _)⟩
    obtain ⟨th,a,k,ha,hat,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns aligned hatt
    have hth : th<2*ctx.globGrid.base i := by
      simpa only [hconst ox hxB,WithTop.coe_lt_coe] using htheta
    have hki := gridBase_le_of_lt_double ctx.globGrid k i (hlo.trans_lt hth)
    refine ⟨?_,?_⟩
    · exact (ctx.blkCutoff_le_scale B).trans ((hscale.trans (hgap.trans_le hki)).le)
    · intro _ e
      exact (hedges e).trans (hgap.trans_le hki)

theorem outerGlobalCoarse_active_lower_join (ctx : OuterGridCtx D cert hmst)
    (i : Fin ctx.globGrid.len) {u v : Fin (outerStateGraph D cert hmst).N}
    (same : outerGlobalCoarse ctx u v)
    (active : IsOuterGlobActive D cert hmst ctx (2*ctx.globGrid.base i)
      ((outerStateEquiv D cert hmst).symm u)) :
    OuterJoinConnected D cert hmst (fun w => w<ctx.globGrid.base i)
      ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rcases same with same|⟨B,ox,oy,hns,hal,hu,hv,hxB,hyB⟩
  · rcases same with rfl|⟨B,ox,oy,hns,hu,hv,hxB,hyB,path⟩
    · exact Relation.ReflTransGen.refl
    · rw [hu] at active
      have hcut := (outerActive_block_lower_boundary ctx B hns ox hxB i active).1
      rw [hu,hv]
      exact outerJoinConnected_mono D cert hmst (fun w hw => hw.trans_le hcut) path
  · rw [hu] at active
    have hedge := (outerActive_block_lower_boundary ctx B hns ox hxB i active).2 hal
    have hwalk : ∀{x y} (walk : (blockMultigraph (outerRadialParams D cert hmst) B).Walk x y),
        walk.maxEdge<ctx.globGrid.base i := by
      intro x y walk
      induction walk with
      | nil x => exact ctx.globGrid.base_pos i
      | cons e hstep rest ih => exact max_lt (hedge e) ih
    let x := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨ox,hxB⟩
    let y := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨oy,hyB⟩
    have hx : (blockStateEquiv (outerRadialParams D cert hmst) B x).val=ox :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨ox,hxB⟩)
    have hy : (blockStateEquiv (outerRadialParams D cert hmst) B y).val=oy :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨oy,hyB⟩)
    obtain ⟨walk,honly⟩ := (blockMST (outerRadialParams D cert hmst) B).connected x y
    have hconn := outer_blockMST_walk_joinConnected D cert hmst
      (leW:=fun w => w<ctx.globGrid.base i) (fun h₁ h₂ => h₁.trans_lt h₂) B walk honly (hwalk walk)
    rw [hu,hv]
    simpa only [hx,hy] using hconn

end SSSP.Outer
