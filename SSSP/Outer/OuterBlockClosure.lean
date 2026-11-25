import SSSP.Outer.OrdinaryBlockEmbedding
import SSSP.Outer.BlockRepresentatives

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def outerBlockOfIndex (v : Fin (macroFreeWeightedGraph D cert hmst).k) :=
  augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm v)

theorem outerBlockOfIndex_surjective : Function.Surjective (outerBlockOfIndex D cert hmst) := by
  intro B
  let q := (augBlockEquiv D cert hmst).symm B
  obtain ⟨z,hz⟩ := Quotient.exists_rep q
  have hB : augBlockOf D cert hmst z = B := by
    unfold augBlockOf
    rw [hz, Equiv.apply_symm_apply]
  refine ⟨outerStateEquiv D cert hmst z, ?_⟩
  exact (congrArg (augBlockOf D cert hmst) ((outerStateEquiv D cert hmst).symm_apply_apply z)).trans hB

noncomputable def buildOuterBlockRepresentatives :=
  buildBlockRepresentatives (outerBlockOfIndex D cert hmst) (outerBlockOfIndex_surjective D cert hmst)

noncomputable def outerBlockCard (B : Fin (augNumBlocks D cert hmst)) :=
  Fintype.card {v : Fin (macroFreeWeightedGraph D cert hmst).k // outerBlockOfIndex D cert hmst v = B}

 theorem ordinaryBlockSize_le_card (B : Fin (augNumBlocks D cert hmst))
    (x : StateVertex (outerRadialParams D cert hmst))
    (hx : augBlockOf D cert hmst (.ord x) = B) :
    (blockMultigraph (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf x)).n ≤
      outerBlockCard D cert hmst B := by
  let embed := ordinaryBlockEmbed D cert hmst ((outerRadialParams D cert hmst).blockOf x)
  let f : Fin (blockMultigraph (outerRadialParams D cert hmst)
      ((outerRadialParams D cert hmst).blockOf x)).n →
      {v : Fin (macroFreeWeightedGraph D cert hmst).k // outerBlockOfIndex D cert hmst v = B} :=
    fun i => ⟨embed i, (ordinaryBlockEmbed_range D cert hmst B x hx (embed i)).mpr ⟨i,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact ordinaryBlockEmbed_injective D cert hmst _ (congrArg Subtype.val hij)
  exact (Fintype.card_fin _).symm.trans_le (Fintype.card_le_of_injective f hf)

noncomputable def closeOuterBlock
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :
    Comp (Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (⟨reps B,hreps B⟩ :
    {v : Fin (macroFreeWeightedGraph D cert hmst).k // outerBlockOfIndex D cert hmst v = B})) fun chosen =>
  Comp.bind (Comp.emit .branch chosen) fun chosen =>
    match hz : (outerStateEquiv D cert hmst).symm chosen.val with
    | .ord x =>
        (ordinaryEmbeddedTreeBlock D cert hmst trees hmstTrees B x
          ((congrArg (augBlockOf D cert hmst) hz).symm.trans chosen.property)).close labels
    | .treeIn _ => Comp.pure labels
    | .treeOut _ => Comp.pure labels

 theorem closeOuterBlock_mono
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :
    ∀ v, (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val v ≤ labels v := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  · exact EmbeddedTreeBlock.close_mono _ labels
  · intro v; exact le_refl _
  · intro v; exact le_refl _

 theorem closeOuterBlock_outside
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (v : Fin (macroFreeWeightedGraph D cert hmst).k)
    (hv : outerBlockOfIndex D cert hmst v ≠ B) :
    (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val v = labels v := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  · exact EmbeddedTreeBlock.close_outside _ labels v hv
  · rfl
  · rfl

 theorem closeOuterBlock_nonneg
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (hn : ∀ v, (0 : WithTop ℝ) ≤ labels v) :
    ∀ v, 0 ≤ (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val v := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  · exact EmbeddedTreeBlock.close_nonneg _ labels hn
  · exact hn
  · exact hn

 theorem closeOuterBlock_lower
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (seed : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ)
    (hn : ∀ v, (0 : WithTop ℝ) ≤ labels v)
    (hf : BottleneckLowerInv (macroFreeWeightedGraph D cert hmst) seed labels) :
    BottleneckLowerInv (macroFreeWeightedGraph D cert hmst) seed
      (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  · exact EmbeddedTreeBlock.close_lower _ seed labels hn hf
  · exact hf
  · exact hf

theorem outerBlock_singleton_eq
    (B : Fin (augNumBlocks D cert hmst)) (z : AugState D cert hmst)
    (hsingle : ∀ y, AugInSameBlock D cert hmst z y → y = z)
    (hz : augBlockOf D cert hmst z = B)
    (u v : Fin (macroFreeWeightedGraph D cert hmst).k)
    (hu : outerBlockOfIndex D cert hmst u = B) (hv : outerBlockOfIndex D cert hmst v = B) : u = v := by
  let eqv := outerStateEquiv D cert hmst
  have hzu := (augBlockOf_eq_iff D cert hmst z (eqv.symm u)).mp (hz.trans hu.symm)
  have hzv := (augBlockOf_eq_iff D cert hmst z (eqv.symm v)).mp (hz.trans hv.symm)
  exact eqv.symm.injective ((hsingle _ hzu).trans (hsingle _ hzv).symm)

 theorem closeOuterBlock_internal
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (hn : ∀ v, (0 : WithTop ℝ) ≤ labels v)
    (u v : Fin (macroFreeWeightedGraph D cert hmst).k) (w : ℝ)
    (hu : outerBlockOfIndex D cert hmst u = B) (hv : outerBlockOfIndex D cert hmst v = B)
    (he : (v,w) ∈ (macroFreeWeightedGraph D cert hmst).adj u) :
    (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val v ≤
      max ((closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val u) (w : WithTop ℝ) := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  · exact EmbeddedTreeBlock.close_internal _ labels hn u v w hu hv he
  next p hp =>
    have htag : augBlockOf D cert hmst (.treeIn p) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    have huv := outerBlock_singleton_eq D cert hmst B (.treeIn p)
      (fun y hy => (special_treeIn_singleton_block D cert hmst p y).mp hy) htag u v hu hv
    subst v
    exact le_max_left _ _
  next p hp =>
    have htag : augBlockOf D cert hmst (.treeOut p) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    have huv := outerBlock_singleton_eq D cert hmst B (.treeOut p)
      (fun y hy => (special_treeOut_singleton_block D cert hmst p y).mp hy) htag u v hu hv
    subst v
    exact le_max_left _ _

 theorem closeOuterBlock_cost
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (macroFreeWeightedGraph D cert hmst).k → WithTop ℝ) :
    (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).cost ≤
      106 * outerBlockCard D cert hmst B + 6 := by
  unfold closeOuterBlock
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  split
  next x hx =>
    have htag : augBlockOf D cert hmst (.ord x) = B :=
      (congrArg (augBlockOf D cert hmst) hx).symm.trans (hreps B)
    let N := ordinaryEmbeddedTreeBlock D cert hmst trees hmstTrees B x htag
    have hc := N.close_cost labels
    have hn := ordinaryBlockSize_le_card D cert hmst B x htag
    change N.graph.n ≤ outerBlockCard D cert hmst B at hn
    change 1 + (1 + (N.close labels).cost) ≤ _
    omega
  · simp only [Comp.pure_cost]; omega
  · simp only [Comp.pure_cost]; omega

 theorem outerBlockCard_sum :
    (∑ B : Fin (augNumBlocks D cert hmst), outerBlockCard D cert hmst B) =
      Fintype.card (AugState D cert hmst) := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (outerBlockOfIndex D cert hmst))
  have h0 : (∑ B : Fin (augNumBlocks D cert hmst), outerBlockCard D cert hmst B) =
      (macroFreeWeightedGraph D cert hmst).k := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, outerBlockCard] using h
  exact h0.trans (by rfl)

 theorem outerBlockBudget_sum :
    (∑ B : Fin (augNumBlocks D cert hmst), (106 * outerBlockCard D cert hmst B + 6)) ≤ 672 * G.n := by
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, outerBlockCard_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hn := card_augState_le D cert hmst
  have hb := augNumBlocks_le D cert hmst
  omega

 theorem closeOuterBlock_reverse_lower
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (reverseMacroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (seed : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ)
    (hn : ∀ v, (0 : WithTop ℝ) ≤ labels v)
    (hf : BottleneckLowerInv (reverseMacroFreeWeightedGraph D cert hmst) seed labels) :
    BottleneckLowerInv (reverseMacroFreeWeightedGraph D cert hmst) seed
      (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  next x hp =>
    have htag : augBlockOf D cert hmst (.ord x) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    exact (ordinaryReverseEmbeddedTreeBlock D cert hmst trees hmstTrees B x htag).close_lower seed labels hn hf
  · exact hf
  · exact hf

 theorem closeOuterBlock_reverse_internal
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (reverseMacroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (B : Fin (augNumBlocks D cert hmst))
    (labels : Fin (reverseMacroFreeWeightedGraph D cert hmst).k → WithTop ℝ) (hn : ∀ v, (0 : WithTop ℝ) ≤ labels v)
    (u v : Fin (reverseMacroFreeWeightedGraph D cert hmst).k) (w : ℝ)
    (hu : outerBlockOfIndex D cert hmst u = B) (hv : outerBlockOfIndex D cert hmst v = B)
    (he : (v,w) ∈ (reverseMacroFreeWeightedGraph D cert hmst).adj u) :
    (closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val v ≤
      max ((closeOuterBlock D cert hmst trees hmstTrees reps hreps B labels).val u) (w : WithTop ℝ) := by
  unfold closeOuterBlock
  simp only [Comp.bind_val', Comp.emit_val]
  split
  next x hp =>
    have htag : augBlockOf D cert hmst (.ord x) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    exact (ordinaryReverseEmbeddedTreeBlock D cert hmst trees hmstTrees B x htag).close_internal labels hn u v w hu hv he
  next p hp =>
    have htag : augBlockOf D cert hmst (.treeIn p) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    have huv := outerBlock_singleton_eq D cert hmst B (.treeIn p)
      (fun y hy => (special_treeIn_singleton_block D cert hmst p y).mp hy) htag u v hu hv
    subst v
    exact le_max_left _ _
  next p hp =>
    have htag : augBlockOf D cert hmst (.treeOut p) = B :=
      (congrArg (augBlockOf D cert hmst) hp).symm.trans (hreps B)
    have huv := outerBlock_singleton_eq D cert hmst B (.treeOut p)
      (fun y hy => (special_treeOut_singleton_block D cert hmst p y).mp hy) htag u v hu hv
    subst v
    exact le_max_left _ _

end SSSP.Outer
