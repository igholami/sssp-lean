import SSSP.Outer.StoredNumericMSTThresholdConnectivity
import SSSP.Outer.StoredNumericPaperPreparation
import SSSP.Outer.OuterAlignedWindows
import SSSP.Outer.OuterBlockGrids
import SSSP.Local.LocalGeneralGraph

/-! Erased geometry transports actual local edge weights to the paper block
bounds. Runtime event producers continue to use the actual graph/ID arrays. -/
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
  (grid : StoredNumericGridPreparation columns base)

 theorem numericBlockEdge_paperEdge (B : Fin stars.blocks.size) (e : Fin (stars.trees B).data.graph.m) :
    ∃(B0 : Fin (outerRadialParams D cert hmst).numBlocks)
      (edge : Fin (blockMultigraph (outerRadialParams D cert hmst) B0).m),
      B=grid.paperBlock B0 ∧ (stars.trees B).data.graph.w e=(blockMultigraph (outerRadialParams D cert hmst) B0).w edge := by
  obtain ⟨B0,x,y,edge,hB,hx,hy,hxB,hyB,ha,hw⟩ := numericBlockEdge_geometry grid B e
  let i := (blockStateEquiv (outerRadialParams D cert hmst) B0).symm ⟨x,hxB⟩
  let j := (blockStateEquiv (outerRadialParams D cert hmst) B0).symm ⟨y,hyB⟩
  have hm : (i,j,edge)∈blockEdgeList (outerRadialParams D cert hmst) B0 := by
    rw [mem_blockEdgeList]
    simpa only [i,j,Equiv.apply_symm_apply] using ha
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem hm
  refine ⟨B0,⟨k,hk⟩,hB,?_⟩
  change (stars.trees B).data.graph.w e=(outerPrunedGraph D cert hmst).w
    ((blockEdgeList (outerRadialParams D cert hmst) B0)[k]).2.2
  rw [he]
  exact hw

 include grid in
 theorem numericBlockEdge_positive (B : Fin stars.blocks.size) (e : Fin (stars.trees B).data.graph.m) :
    0<(stars.trees B).data.graph.w e := by
  obtain ⟨B0,edge,hB,hw⟩ := numericBlockEdge_paperEdge grid B e
  rw [hw]
  exact blockMultigraph_w_pos (outerRadialParams D cert hmst) B0 edge

 theorem numericBlockEdge_separate_top (B : Fin stars.blocks.size)
    (hns : 2≤columns.counts B.castSucc) (e : Fin (stars.trees B).data.graph.m) :
    (stars.trees B).data.graph.w e<(2:ℝ)^(outerSeparateSteps D)*grid.cutoff B := by
  obtain ⟨B0,edge,hB,hw⟩ := numericBlockEdge_paperEdge grid B e
  have hn : 2≤blockSize (outerRadialParams D cert hmst) B0 := by
    rw [hB,grid.paperCount] at hns
    exact hns
  have hh := outerBlockWeight_lt_separateTop grid.paperPreparation B0 hn edge
  rw [hw,hB]
  exact hh

 theorem numericAlignedBlockRange_coverage (B : Fin stars.blocks.size)
    (hal : grid.alignment.alignment.aligned B=true) (idx : Fin cert.dict.length) (a : ℝ)
    (entry : grid.alignment.entry B=some (idx,a)) (e : Fin (stars.trees B).data.graph.m)
    (above : grid.cutoff B≤(stars.trees B).data.graph.w e) :
    ∃lo hi,(grid.result.ranges idx).val=some (lo,hi) ∧
      ∃i : Fin grid.result.support.grid.len,
        grid.result.support.grid.base i≤(stars.trees B).data.graph.w e ∧
        (stars.trees B).data.graph.w e<2*grid.result.support.grid.base i ∧ lo ≤ i.val ∧ i.val ≤ hi := by
  obtain ⟨B0,edge,hB,hw⟩ := numericBlockEdge_paperEdge grid B e
  have hal0 : grid.paperPreparation.inputs.aligned B0=true := by
    change grid.alignment.alignment.aligned (grid.paperBlock B0)=true
    rw [←hB]
    exact hal
  have entry0 : grid.paperPreparation.entry B0=some (idx,a) := by
    change grid.alignment.entry (grid.paperBlock B0)=some (idx,a)
    rw [←hB]
    exact entry
  have above0 : grid.paperPreparation.inputs.cutoff B0≤(blockMultigraph (outerRadialParams D cert hmst) B0).w edge := by
    change grid.cutoff (grid.paperBlock B0)≤_
    rw [←hB,←hw]
    exact above
  have hh := outerAlignedBlockRange_coverage grid.paperPreparation B0 hal0 idx a entry0 edge above0
  rw [hw]
  exact hh

 theorem numericBlock_cutoff_positive (B : Fin stars.blocks.size) (hns : 2≤columns.counts B.castSucc) :
    0<grid.cutoff B := by
  have hsome : ∃i,columns.ordinaryBlock i=B := by
    have hc := hns
    rw [columns.counts_eq,countIndexedStates_val] at hc
    simp only [Nat.zero_add] at hc
    have positive : 0<((List.finRange prep.ordinary.packing.arrays.inverse.size).filter
        (fun i =>decide ((columns.ordinaryBlock i).castSucc=B.castSucc))).length := by omega
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp positive)
    have he := of_decide_eq_true (List.mem_filter.mp hi).2
    exact ⟨i,Fin.castSucc_inj.mp he⟩
  obtain ⟨i,hi⟩ := hsome
  let x := prep.ordinary.packing.index.symm i
  let B0 := (outerRadialParams D cert hmst).blockOf x
  have hB : B=grid.paperBlock B0 := by
    rw [grid.paperBlock_eq B0 x rfl,Equiv.apply_symm_apply,hi]
  have hn : 2≤blockSize (outerRadialParams D cert hmst) B0 := by rw [hB,grid.paperCount] at hns;exact hns
  have hh := grid.paperCtx.blkCutoff_pos B0 hn
  simpa only [grid.paperCtx_cutoff,←hB] using hh

end SSSP.Outer
