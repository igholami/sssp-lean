import SSSP.Outer.OuterGlobalBlockSeparation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem outerJoinVertex_block_isol {leW : ℝ→Prop}
    {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hnoJoin : ∀z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z=B →
      ∀th : ℝ,augTheta D cert hmst (.ord z)=(th : WithTop ℝ) → ¬leW th)
    {x : StateVertex (outerRadialParams D cert hmst)}
    (hxB : (outerRadialParams D cert hmst).blockOf x=B)
    {y : OuterJoinVertex D cert hmst}
    (path : Relation.ReflTransGen (OuterJoinEdge D cert hmst leW) (.inl (.ord x)) y) :
    ∃oy : StateVertex (outerRadialParams D cert hmst),y=.inl (.ord oy) ∧
      (outerRadialParams D cert hmst).blockOf oy=B := by
  let P := outerRadialParams D cert hmst
  induction path with
  | refl => exact ⟨x,rfl,hxB⟩
  | @tail a c _ hstep ih =>
    obtain ⟨oa,rfl,hoaB⟩ := ih
    cases c with
    | inl zc =>
      cases zc with
      | ord oc =>
        obtain ⟨w,hbm,_⟩ := hstep
        obtain ⟨i,harc,_⟩ := hasArc_of_isBlockMSTEdge P hbm
        have hsame : P.blockOf oa=P.blockOf oc :=
          (P.blockOf_eq_iff oa oc).mpr (Relation.ReflTransGen.single ⟨i,harc⟩)
        exact ⟨oc,rfl,hsame.symm.trans hoaB⟩
      | treeIn _ => simp [OuterJoinEdge] at hstep
      | treeOut _ => simp [OuterJoinEdge] at hstep
    | inr p =>
      obtain ⟨_,th,hth,hlw⟩ := hstep
      exact absurd hlw (hnoJoin oa hoaB th hth)

variable {D cert hmst}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

private theorem gridBase_cast {A B : DoublingGrid} (h : A=B) (i : Fin B.len) :
    A.base (Fin.cast (congrArg DoublingGrid.len h).symm i)=B.base i := by cases h;rfl
 theorem outerGlobal_unaligned_block_edges_lt_vertex
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (i : Fin p.support.grid.len) (y : OuterJoinVertex D cert hmst)
    (different : outerGlobalJoinIndex terminals (.inl (.ord ox))≠outerGlobalJoinIndex terminals y)
    (path : Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<2*p.support.grid.base i)) (.inl (.ord ox)) y) :
    ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e<p.support.grid.base i := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  have hgrid : ctx.globGrid=p.support.grid := p.grid_eq
  let j : Fin ctx.globGrid.len := Fin.cast (congrArg DoublingGrid.len hgrid).symm i
  have hbase : ctx.globGrid.base j=p.support.grid.base i := gridBase_cast hgrid i
  have hpath : Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<2*ctx.globGrid.base j)) (.inl (.ord ox)) y := by
    simpa only [hbase] using path
  have outside : ¬∃oy,y=.inl (.ord oy) ∧ (outerRadialParams D cert hmst).blockOf oy=B := by
    rintro ⟨oy,hy,hyB⟩
    rw [hy] at different
    exact different (congrArg (Fin.castAdd G.n) (outerGlobal_same_unaligned_block terminals B hal ox oy hxB hyB))
  have hnotAligned : ¬ctx.blkAligned B := by
    change ¬p.inputs.aligned B=true
    simp only [hal,Bool.false_eq_true,not_false_eq_true]
  have hatt : ctx.blkHasAtt B := by
    by_contra hno
    apply outside
    exact outerJoinVertex_block_isol D cert hmst (by
      intro z hzB th hth hlt
      exact hno ((ctx.blkHasAtt_iff B).mpr ⟨z,hzB,by rw [hth];exact WithTop.coe_lt_top _⟩)) hxB hpath
  obtain ⟨th,a,k,ha,hle,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns hnotAligned hatt
  have hkj : k.val≤j.val := by
    by_contra hnot
    have hjk : j.val<k.val := by omega
    have hstep := ctx.globGrid.base_strictMono hjk
    apply outside
    exact outerJoinVertex_block_isol D cert hmst (by
      intro z hzB w hw hlt
      have he : w=th := WithTop.coe_injective (hw.symm.trans (hconst z hzB))
      rw [he] at hlt
      linarith) hxB hpath
  have hmono : ctx.globGrid.base k≤ctx.globGrid.base j := by
    rcases eq_or_lt_of_le hkj with he|hlt
    · have hk : k=j := Fin.ext he
      rw [hk]
    · have hh := ctx.globGrid.base_strictMono hlt
      have hp := ctx.globGrid.base_pos k
      linarith
  intro e
  exact (hedges e).trans ((hgap.trans_le hmono).trans_eq hbase)

variable (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGlobalRecords_active_lift_vertex (W : ℝ) (hW : 0<W)
    (x y : OuterJoinVertex D cert hmst)
    (different : outerGlobalJoinIndex terminals x≠outerGlobalJoinIndex terminals y)
    (path : Relation.EqvGen (strictWeightedRecordEdge
      ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals x) (outerGlobalJoinIndex terminals y)) :
    outerGlobalJoinActive (p:=p) W x ∧ outerGlobalJoinActive (p:=p) W y ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<W)) x y := by
  apply active_projection_lift (outerGlobalJoinIndex terminals) (outerGlobalJoinActive (p:=p) W)
    (OuterJoinEdge D cert hmst (fun w => w<W)) _
    (fun a b h => outerJoinEdge_symm D cert hmst h)
    (outerGlobalJoinIndex_active_fiber terminals W hW) ?_ different path
  intro a b hab
  obtain ⟨w,hr,hw⟩ := hab
  exact outerGlobalRecord_active_edge terminals threshold hthreshold cuts hcuts (a,b,w) hr W hw

theorem outerGlobalClassForest_query_block_edges_lt
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (i : Fin p.support.grid.len) (y : OuterJoinVertex D cert hmst)
    (different : outerGlobalJoinIndex terminals (.inl (.ord ox))≠outerGlobalJoinIndex terminals y)
    (query : ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
      (outerGlobalJoinIndex terminals (.inl (.ord ox))) (outerGlobalJoinIndex terminals y)).val≤
        (p.support.grid.base i : WithTop ℝ)) :
    ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e<p.support.grid.base i := by
  have hrecords := ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.threshold i _ _).mp query
  have hpath := (outerGlobalRecords_active_lift_vertex terminals threshold hthreshold cuts hcuts
    (2*p.support.grid.base i) (by linarith [p.support.grid.base_pos i])
    (.inl (.ord ox)) y different hrecords).2.2
  exact outerGlobal_unaligned_block_edges_lt_vertex terminals B hal hns ox hxB i y different hpath

end SSSP.Outer
