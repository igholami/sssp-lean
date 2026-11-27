import SSSP.Outer.OuterInnerSources

/-! Every actual inner event is strictly below half of every attachment of
its unaligned block. Thus its doubled node boundary remains internal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  {trees : OuterBlockSelections D cert hmst}

theorem outerInnerEvent_twice_lower_lt_theta
    (e : OuterInnerEvent p index parts trees)
    (z : StateVertex (outerRadialParams D cert hmst))
    (hzB : (outerRadialParams D cert hmst).blockOf z=e.original.1)
    (th : ℝ) (hth : augTheta D cert hmst (.ord z)=(th : WithTop ℝ)) : 2*e.lower<th := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  let B := e.original.1
  have hcanonical : e.original.2.edge∈(blockMST (outerRadialParams D cert hmst) B).edges := by
    have hh := e.original.2.selected
    rw [←List.mem_toFinset,(trees B).selected_spec,(trees B).tree_eq] at hh
    exact hh
  have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) B _ hcanonical
  have hal : ¬ctx.blkAligned B := by
    change ¬p.inputs.aligned B=true
    rw [e.original.2.unaligned]
    decide
  have hatt : ctx.blkHasAtt B := (ctx.blkHasAtt_iff B).mpr ⟨z,hzB,by rw [hth];exact WithTop.coe_lt_top _⟩
  obtain ⟨thU,a,k,ha,hat,hscale,hconst,hedges,hsep,hlo,hhi,hgap⟩ := ctx.unaligned_spec B hns hal hatt
  have hvalue : th=thU := WithTop.coe_injective (hth.symm.trans (hconst z hzB))
  have hedge := hedges e.original.2.edge
  have hlower := e.lower_le
  rw [e.original.2.weight_eq] at hlower
  rw [hvalue]
  linarith

end SSSP.Outer
