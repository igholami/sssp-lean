import SSSP.Outer.OuterGlobalJoinLifting
import SSSP.Local.ClassedJoinForestArbitraryThreshold

/-! Actual global queries cannot connect an ordinary part to another global
terminal below that part's block cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

theorem outerOrdinary_not_active_cutoff (ctx : OuterGridCtx D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) :
    ¬IsOuterGlobActive D cert hmst ctx (ctx.blkCutoff B) (.ord ox) := by
  rintro (htheta|⟨oy,he,hal,hcut⟩)
  · obtain ⟨th,hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (htheta.trans (WithTop.coe_lt_top _)))
    have hth' : augTheta D cert hmst (.ord ox)=(th : WithTop ℝ) := hth.symm
    have hlt : th<ctx.blkCutoff B := by simpa only [hth',WithTop.coe_lt_coe] using htheta
    exact outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hxB hth' hlt
  · have heq : ox=oy := AugState.ord.inj he
    subst oy
    have hh : ctx.blkCutoff B<ctx.blkCutoff B := by simpa only [hxB] using hcut
    exact (lt_irrefl _) hh

theorem outerUnaligned_not_active_double_cutoff (ctx : OuterGridCtx D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B) (unaligned : ¬ctx.blkAligned B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) :
    ¬IsOuterGlobActive D cert hmst ctx (2*ctx.blkCutoff B) (.ord ox) := by
  rintro (htheta|⟨oy,he,hal,hcut⟩)
  · have hatt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr
      ⟨ox,hxB,htheta.trans (WithTop.coe_lt_top _)⟩
    obtain ⟨th,a,k,ha,hat,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns unaligned hatt
    have hlt : th<2*ctx.blkCutoff B := by simpa only [hconst ox hxB,WithTop.coe_lt_coe] using htheta
    rw [ctx.blkCutoff_notAligned B unaligned] at hlt
    linarith
  · have heq : ox=oy := AugState.ord.inj he
    subst oy
    exact unaligned (by simpa only [hxB] using hal)

variable {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest

private theorem gridBase_cast_forward {A B : DoublingGrid} (h : A=B) (i : Fin A.len) :
    B.base (Fin.cast (congrArg DoublingGrid.len h) i)=A.base i := by cases h;rfl

theorem outerGlobalClassForest_cutoff_query_lower
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (v : Fin parts.size)
    (different : terminals.stateTerminal (index (.ord ox))≠terminals.partition.part v) :
    (p.inputs.cutoff B : WithTop ℝ)≤
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
        (outerGlobalJoinIndex terminals (.inl (.ord ox))) (Fin.castAdd G.n (terminals.partition.part v))).val := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  let source := (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val
  let y := index.symm (parts.representative v)
  have hy : terminals.stateTerminal (index y)=terminals.partition.part v := by
    simp only [OuterGlobalTerminals.stateTerminal,y,Equiv.apply_symm_apply,parts.representative_part]
  have hproject : outerGlobalJoinIndex terminals (.inl y)=Fin.castAdd G.n (terminals.partition.part v) :=
    congrArg (Fin.castAdd G.n) hy
  have hdiff : terminals.stateTerminal (index (.ord ox))≠terminals.stateTerminal (index y) := by
    rw [hy]
    exact different
  apply le_of_not_gt
  intro hquery
  have hqueryY : ((buildClassedJoinForest source).val.index.query
      (outerGlobalJoinIndex terminals (.inl (.ord ox))) (outerGlobalJoinIndex terminals (.inl y))).val<
      (p.inputs.cutoff B : WithTop ℝ) := by rw [hproject];exact hquery
  have hpositive := outerStoredCutoff_pos p B hns
  by_cases aligned : ctx.blkAligned B
  · obtain ⟨k,hk,hscale⟩ := ctx.blkCutoff_aligned B aligned
    have hgrid : ctx.globGrid=p.support.grid := p.grid_eq
    let i : Fin p.support.grid.len := Fin.cast (congrArg DoublingGrid.len hgrid) k
    have hbase : p.support.grid.base i=p.inputs.cutoff B :=
      (gridBase_cast_forward hgrid k).trans hk.symm
    have hboundary := (buildClassedJoinForest_strict_boundary source i
      (outerGlobalJoinIndex terminals (.inl (.ord ox))) (outerGlobalJoinIndex terminals (.inl y))).mp
      (by simpa only [hbase] using hqueryY)
    have hrecords : Relation.EqvGen (strictWeightedRecordEdge
        (source.map ClassifiedJoinRecord.original) (p.inputs.cutoff B))
        (outerGlobalJoinIndex terminals (.inl (.ord ox))) (outerGlobalJoinIndex terminals (.inl y)) := by
      apply Relation.EqvGen.mono _ _ _ hboundary
      intro a b hab
      obtain ⟨w,hm,hw⟩ := hab
      exact ⟨w,hm,by simpa only [hbase] using hw⟩
    have hactive := (outerGlobalRecords_active_lift terminals threshold hthreshold cuts hcuts
      (p.inputs.cutoff B) hpositive (.ord ox) y hdiff hrecords).1
    exact outerOrdinary_not_active_cutoff ctx B ox hxB hactive
  · have hrecords := buildClassedJoinForest_strict_original_sound source (p.inputs.cutoff B) hpositive
      (outerGlobalJoinIndex terminals (.inl (.ord ox))) (outerGlobalJoinIndex terminals (.inl y)) hqueryY
    have hactive := (outerGlobalRecords_active_lift terminals threshold hthreshold cuts hcuts
      (2*p.inputs.cutoff B) (by linarith) (.ord ox) y hdiff hrecords).1
    exact outerUnaligned_not_active_double_cutoff ctx B hns aligned ox hxB hactive

end SSSP.Outer
