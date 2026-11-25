import SSSP.Outer.OuterBlockClosure
import SSSP.Outer.BlockCrossEdges
import SSSP.Outer.BlockBottleneckPropagation

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def outerForwardBottleneckSystem
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B) :
    BlockBottleneckSystem (macroFreeWeightedGraph D cert hmst) where
  numBlocks := augNumBlocks D cert hmst
  blockOf := outerBlockOfIndex D cert hmst
  crossEdges := blockCrossEdges D cert hmst false
  cross_mem := by
    intro B u v w
    let eqv := outerStateEquiv D cert hmst
    have hh := blockCrossEdges_forward_mem D cert hmst B (eqv.symm u) (eqv.symm v) w
    exact Eq.mp (congrArg₂ (fun a b =>
      (a,b,w) ∈ blockCrossEdges D cert hmst false B ↔
        outerBlockOfIndex D cert hmst u = B ∧ outerBlockOfIndex D cert hmst v ≠ B ∧
        (b,w) ∈ (macroFreeWeightedGraph D cert hmst).adj a)
      (eqv.apply_symm_apply u) (eqv.apply_symm_apply v)) hh
  close := closeOuterBlock D cert hmst trees htrees reps hreps
  close_mono := closeOuterBlock_mono D cert hmst trees htrees reps hreps
  close_outside := closeOuterBlock_outside D cert hmst trees htrees reps hreps
  close_nonneg := closeOuterBlock_nonneg D cert hmst trees htrees reps hreps
  close_internal := closeOuterBlock_internal D cert hmst trees htrees reps hreps
  close_lower := fun B seed labels hn hf => closeOuterBlock_lower D cert hmst trees htrees reps hreps B labels seed hn hf
  closeBudget := fun B => 106 * outerBlockCard D cert hmst B + 6
  close_cost := closeOuterBlock_cost D cert hmst trees htrees reps hreps

noncomputable def outerReverseBottleneckSystem
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B) :
    BlockBottleneckSystem (reverseMacroFreeWeightedGraph D cert hmst) where
  numBlocks := augNumBlocks D cert hmst
  blockOf := outerBlockOfIndex D cert hmst
  crossEdges := blockCrossEdges D cert hmst true
  cross_mem := by
    intro B u v w
    let eqv := outerStateEquiv D cert hmst
    have hh := blockCrossEdges_reverse_mem D cert hmst B (eqv.symm u) (eqv.symm v) w
    exact Eq.mp (congrArg₂ (fun a b =>
      (a,b,w) ∈ blockCrossEdges D cert hmst true B ↔
        outerBlockOfIndex D cert hmst u = B ∧ outerBlockOfIndex D cert hmst v ≠ B ∧
        (b,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj a)
      (eqv.apply_symm_apply u) (eqv.apply_symm_apply v)) hh
  close := closeOuterBlock D cert hmst trees htrees reps hreps
  close_mono := closeOuterBlock_mono D cert hmst trees htrees reps hreps
  close_outside := closeOuterBlock_outside D cert hmst trees htrees reps hreps
  close_nonneg := closeOuterBlock_nonneg D cert hmst trees htrees reps hreps
  close_internal := closeOuterBlock_reverse_internal D cert hmst trees htrees reps hreps
  close_lower := fun B seed labels hn hf => closeOuterBlock_reverse_lower D cert hmst trees htrees reps hreps B labels seed hn hf
  closeBudget := fun B => 106 * outerBlockCard D cert hmst B + 6
  close_cost := closeOuterBlock_cost D cert hmst trees htrees reps hreps

theorem outerForwardCross_adj (u v : Fin (macroFreeWeightedGraph D cert hmst).k) (w : ℝ)
    (he : (v,w) ∈ (macroFreeWeightedGraph D cert hmst).adj u)
    (hne : outerBlockOfIndex D cert hmst u ≠ outerBlockOfIndex D cert hmst v) :
    outerBlockOfIndex D cert hmst v ∈ (builtOuterQuotient D cert hmst).adj (outerBlockOfIndex D cert hmst u) := by
  let eqv := outerStateEquiv D cert hmst
  have he' := Eq.mpr (congrArg₂ (fun a b => (b,w) ∈ (macroFreeWeightedGraph D cert hmst).adj a)
    (eqv.apply_symm_apply u) (eqv.apply_symm_apply v)) he
  obtain ⟨k,ha,hm,_⟩ := (macroFreeWeightedGraph_mem D cert hmst (eqv.symm u) (eqv.symm v) w).mp he'
  apply (builtOuterQuotient_adj D cert hmst _ _).mpr
  exact (mem_augBlockQuotient_adj_iff D cert hmst _ _).mpr ⟨hne,_,_,k,rfl,rfl,ha,hm⟩

theorem outerReverseCross_adj (u v : Fin (reverseMacroFreeWeightedGraph D cert hmst).k) (w : ℝ)
    (he : (v,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj u)
    (hne : outerBlockOfIndex D cert hmst u ≠ outerBlockOfIndex D cert hmst v) :
    outerBlockOfIndex D cert hmst v ∈ (builtOuterReverseQuotient D cert hmst).adj (outerBlockOfIndex D cert hmst u) := by
  let eqv := outerStateEquiv D cert hmst
  have he' := Eq.mpr (congrArg₂ (fun a b => (b,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj a)
    (eqv.apply_symm_apply u) (eqv.apply_symm_apply v)) he
  obtain ⟨k,ha,hm,_⟩ := (reverseMacroFreeWeightedGraph_mem D cert hmst (eqv.symm u) (eqv.symm v) w).mp he'
  apply (builtOuterReverseQuotient_adj D cert hmst _ _).mpr
  exact (mem_augBlockQuotient_adj_iff D cert hmst _ _).mpr ⟨Ne.symm hne,_,_,k,rfl,rfl,ha,hm⟩

noncomputable def forwardOuterBlockOrder :=
  topoSortDAG (builtOuterQuotient D cert hmst) (builtOuterQuotient_isDAG D cert hmst)
noncomputable def reverseOuterBlockOrder :=
  topoSortDAG (builtOuterReverseQuotient D cert hmst) (builtOuterReverseQuotient_isDAG D cert hmst)

set_option maxHeartbeats 0 in
theorem forwardOuterBlockOrder_correct
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (seed : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (hn : ∀ v, 0 ≤ seed v) :
    ∀ v lo, lo ≤ ((outerForwardBottleneckSystem D cert hmst trees htrees reps hreps).sweep
      (forwardOuterBlockOrder D cert hmst).val seed).val v ↔
      ∀ s (p : (macroFreeWeightedGraph D cert hmst).Walk s v), lo ≤ carryBottleneck p (seed s) := by
  let order := (forwardOuterBlockOrder D cert hmst).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct (builtOuterQuotient D cert hmst) (builtOuterQuotient_isDAG D cert hmst)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply BlockBottleneckSystem.sweep_correct (outerForwardBottleneckSystem D cert hmst trees htrees reps hreps) (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) seed hn
  intro u v w he hne
  exact htop _ _ (outerForwardCross_adj D cert hmst u v w he hne)

set_option maxHeartbeats 0 in
theorem reverseOuterBlockOrder_correct
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (seed : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (hn : ∀ v, 0 ≤ seed v) :
    ∀ v lo, lo ≤ ((outerReverseBottleneckSystem D cert hmst trees htrees reps hreps).sweep
      (reverseOuterBlockOrder D cert hmst).val seed).val v ↔
      ∀ s (p : (reverseMacroFreeWeightedGraph D cert hmst).Walk s v), lo ≤ carryBottleneck p (seed s) := by
  let order := (reverseOuterBlockOrder D cert hmst).val
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct (builtOuterReverseQuotient D cert hmst) (builtOuterReverseQuotient_isDAG D cert hmst)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C => order.idxOf B < order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  apply BlockBottleneckSystem.sweep_correct (outerReverseBottleneckSystem D cert hmst trees htrees reps hreps) (fun B => order.idxOf B) _ order hsort
    (fun B => hperm.mem_iff.mpr (List.mem_finRange B)) seed hn
  intro u v w he hne
  exact htop _ _ (outerReverseCross_adj D cert hmst u v w he hne)

end SSSP.Outer
