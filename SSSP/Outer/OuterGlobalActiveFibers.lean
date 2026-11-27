import SSSP.Outer.OuterGlobalFiberRelation
import SSSP.Primitives.ActiveProjectionConnectivity

/-! Contracted fibers touched by global threshold events are already connected
at that threshold. In an unaligned block, all attachments have one finite
height and every block edge lies strictly below it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

 theorem outerActive_ordinary_theta (ctx : OuterGridCtx D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (hal : ¬ctx.blkAligned B)
    (W : ℝ) (active : IsOuterGlobActive D cert hmst ctx W (.ord ox)) :
    augTheta D cert hmst (.ord ox)<(W : WithTop ℝ) := by
  rcases active with h|⟨oy,he,hal',hcut⟩
  · exact h
  · have hxy : ox=oy := AugState.ord.inj he
    subst oy
    rw [hxB] at hal'
    exact False.elim (hal hal')

 theorem sameOuterPart_active_join (ctx : OuterGridCtx D cert hmst)
    (W : ℝ) {u v : Fin (outerStateGraph D cert hmst).N}
    (same : SameOuterPart D cert hmst ctx u v)
    (active : IsOuterGlobActive D cert hmst ctx W ((outerStateEquiv D cert hmst).symm u)) :
    IsOuterGlobActive D cert hmst ctx W ((outerStateEquiv D cert hmst).symm v) ∧
      OuterJoinConnected D cert hmst (fun w => w<W)
        ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rcases same with rfl|⟨B,ox,oy,hns,hu,hv,hxB,hyB,path⟩
  · exact ⟨active,Relation.ReflTransGen.refl⟩
  · rw [hu] at active
    have hcut : ctx.blkCutoff B<W := by
      rcases active with htheta|⟨oz,he,hal,hcut⟩
      · obtain ⟨th,hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (htheta.trans (WithTop.coe_lt_top W)))
        have hthW : th<W := by simpa only [←hth,WithTop.coe_lt_coe] using htheta
        have hno := outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hxB hth.symm
        exact (le_of_not_gt hno).trans_lt hthW
      · have hxz : ox=oz := AugState.ord.inj he
        subst oz
        simpa only [hxB] using hcut
    have hconn := outerJoinConnected_mono D cert hmst (fun w hw => hw.trans hcut) path
    rw [hu,hv]
    refine ⟨?_,hconn⟩
    by_cases hal : ctx.blkAligned B
    · exact Or.inr ⟨oy,rfl,by simpa only [hyB] using hal,by simpa only [hyB] using hcut⟩
    · have htheta := outerActive_ordinary_theta ctx B ox hxB hal W active
      have hatt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr
        ⟨ox,hxB,htheta.trans (WithTop.coe_lt_top W)⟩
      obtain ⟨th,a,k,ha,hle,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns hal hatt
      have hvalue : (th : WithTop ℝ)<(W : WithTop ℝ) := by simpa only [hconst ox hxB] using htheta
      exact Or.inl (by simpa only [hconst oy hyB] using hvalue)

 theorem outerGlobalCoarse_active_join (ctx : OuterGridCtx D cert hmst)
    (W : ℝ) (hW : 0<W) {u v : Fin (outerStateGraph D cert hmst).N}
    (same : outerGlobalCoarse ctx u v)
    (active : IsOuterGlobActive D cert hmst ctx W ((outerStateEquiv D cert hmst).symm u)) :
    IsOuterGlobActive D cert hmst ctx W ((outerStateEquiv D cert hmst).symm v) ∧
      OuterJoinConnected D cert hmst (fun w => w<W)
        ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rcases same with same|⟨B,ox,oy,hns,hal,hu,hv,hxB,hyB⟩
  · exact sameOuterPart_active_join ctx W same active
  · rw [hu] at active
    have htheta := outerActive_ordinary_theta ctx B ox hxB hal W active
    have hatt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr
      ⟨ox,hxB,htheta.trans (WithTop.coe_lt_top W)⟩
    obtain ⟨th,a,k,ha,hle,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns hal hatt
    have hvalue : (th : WithTop ℝ)<(W : WithTop ℝ) := by simpa only [hconst ox hxB] using htheta
    have hthW : th<W := WithTop.coe_lt_coe.mp hvalue
    have hedge : ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
        (blockMultigraph (outerRadialParams D cert hmst) B).w e<W := by
      intro e
      have hh := hedges e
      linarith
    have hwalk : ∀{x y} (walk : (blockMultigraph (outerRadialParams D cert hmst) B).Walk x y),walk.maxEdge<W := by
      intro x y walk
      induction walk with
      | nil x => exact hW
      | cons e hstep rest ih => exact max_lt (hedge e) ih
    let x := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨ox,hxB⟩
    let y := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨oy,hyB⟩
    have hx : (blockStateEquiv (outerRadialParams D cert hmst) B x).val=ox :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨ox,hxB⟩)
    have hy : (blockStateEquiv (outerRadialParams D cert hmst) B y).val=oy :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨oy,hyB⟩)
    obtain ⟨walk,honly⟩ := (blockMST (outerRadialParams D cert hmst) B).connected x y
    have hconn := outer_blockMST_walk_joinConnected D cert hmst
      (leW:=fun w => w<W) (fun h₁ h₂ => h₁.trans_lt h₂) B walk honly (hwalk walk)
    rw [hu,hv]
    exact ⟨Or.inl (by simpa only [hconst oy hyB] using hvalue),by simpa only [hx,hy] using hconn⟩

variable {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

noncomputable def outerGlobalJoinActive (W : ℝ) : OuterJoinVertex D cert hmst → Prop
  | .inl z => IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) W z
  | .inr _ => True

 theorem outerGlobalJoinIndex_active_fiber (W : ℝ) (hW : 0<W)
    (a b : OuterJoinVertex D cert hmst) (active : outerGlobalJoinActive (p:=p) W a)
    (same : outerGlobalJoinIndex terminals a=outerGlobalJoinIndex terminals b) :
    outerGlobalJoinActive (p:=p) W b ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<W)) a b := by
  cases a with
  | inl z =>
    cases b with
    | inl y =>
      have hval := congrArg (fun v : Fin (terminals.partition.size+G.n) => v.val) same
      change (terminals.stateTerminal (index z)).val=(terminals.stateTerminal (index y)).val at hval
      have hs : terminals.stateTerminal (index z)=terminals.stateTerminal (index y) := Fin.ext hval
      have hcoarse := outerGlobalTerminals_same_coarse terminals hs
      have hlift := outerGlobalCoarse_active_join (mkOuterGridCtxOf D cert hmst p.inputs) W hW hcoarse
        (by simpa only [outerGlobalJoinActive,Equiv.symm_apply_apply] using active)
      simpa only [outerGlobalJoinActive,OuterJoinConnected,Equiv.symm_apply_apply] using hlift
    | inr pivot =>
      have hv := congrArg Fin.val same
      change (terminals.stateTerminal (index z)).val=terminals.partition.size+pivot.val.val at hv
      have hbound := (terminals.stateTerminal (index z)).isLt
      omega
  | inr pivot =>
    cases b with
    | inl z =>
      have hv := congrArg Fin.val same
      change terminals.partition.size+pivot.val.val=(terminals.stateTerminal (index z)).val at hv
      have hbound := (terminals.stateTerminal (index z)).isLt
      omega
    | inr other =>
      have hv := congrArg Fin.val same
      change terminals.partition.size+pivot.val.val=terminals.partition.size+other.val.val at hv
      have he : pivot=other := Subtype.ext (Fin.ext (by omega))
      subst other
      exact ⟨True.intro,Relation.ReflTransGen.refl⟩

end SSSP.Outer
