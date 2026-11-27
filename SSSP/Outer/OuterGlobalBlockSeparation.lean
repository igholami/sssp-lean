import SSSP.Outer.OuterGlobalJoinLifting

/-! An unaligned block participating in a genuine global boundary component
has all its inner edge weights below the lower global boundary. Distinct
computed global terminal IDs certify that a join path leaves the block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

 theorem outerGlobal_same_unaligned_block
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (ox oy : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (hyB : (outerRadialParams D cert hmst).blockOf oy=B) :
    terminals.stateTerminal (index (.ord ox))=terminals.stateTerminal (index (.ord oy)) := by
  let x := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨ox,hxB⟩
  let y := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨oy,hyB⟩
  have hx : (blockStateEquiv (outerRadialParams D cert hmst) B x).val=ox :=
    congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨ox,hxB⟩)
  have hy : (blockStateEquiv (outerRadialParams D cert hmst) B y).val=oy :=
    congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨oy,hyB⟩)
  have h := terminals.unaligned_block B hal x y
  simpa only [OuterGlobalTerminals.stateTerminal,outerBlockPart,hx,hy] using h

private theorem gridBase_cast {A B : DoublingGrid} (h : A=B) (i : Fin B.len) :
    A.base (Fin.cast (congrArg DoublingGrid.len h).symm i)=B.base i := by
  cases h
  rfl

 theorem outerGlobal_unaligned_block_edges_lt
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (i : Fin p.support.grid.len) (y : AugState D cert hmst)
    (different : terminals.stateTerminal (index (.ord ox))≠terminals.stateTerminal (index y))
    (path : OuterJoinConnected D cert hmst (fun w => w<2*p.support.grid.base i) (.ord ox) y) :
    ∀e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m,
      (blockMultigraph (outerRadialParams D cert hmst) B).w e<p.support.grid.base i := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  have hgrid : ctx.globGrid=p.support.grid := p.grid_eq
  let j : Fin ctx.globGrid.len := Fin.cast (congrArg DoublingGrid.len hgrid).symm i
  have hbase : ctx.globGrid.base j=p.support.grid.base i := gridBase_cast hgrid i
  have hpath : OuterJoinConnected D cert hmst (fun w => w<2*ctx.globGrid.base j) (.ord ox) y := by
    simpa only [hbase] using path
  have outside : ¬∃oy,y=.ord oy ∧ (outerRadialParams D cert hmst).blockOf oy=B := by
    rintro ⟨oy,hy,hyB⟩
    rw [hy] at different
    exact different (outerGlobal_same_unaligned_block terminals B hal ox oy hxB hyB)
  have hnotAligned : ¬ctx.blkAligned B := by
    change ¬p.inputs.aligned B=true
    simp only [hal,Bool.false_eq_true,not_false_eq_true]
  have hatt : ctx.blkHasAtt B := by
    by_contra hno
    apply outside
    exact outerJoinConnected_block_isol D cert hmst (by
      intro z hzB th hth hlt
      exact hno ((ctx.blkHasAtt_iff B).mpr ⟨z,hzB,by rw [hth];exact WithTop.coe_lt_top _⟩)) hxB hpath
  obtain ⟨th,a,k,ha,hle,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns hnotAligned hatt
  have hkj : k.val≤j.val := by
    by_contra hnot
    have hjk : j.val<k.val := by omega
    have hstep := ctx.globGrid.base_strictMono hjk
    apply outside
    exact outerJoinConnected_block_isol D cert hmst (by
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

end SSSP.Outer
