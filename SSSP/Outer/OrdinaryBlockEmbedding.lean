import SSSP.Outer.AugmentedBlockGeometry
import SSSP.Outer.MacroFreeWeightedGraph
import SSSP.Outer.MacroFreeWeightedReverse
import SSSP.Outer.EmbeddedTreeBlock

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ordinaryBlockEmbed (C : Fin (outerRadialParams D cert hmst).numBlocks)
    (i : Fin (blockMultigraph (outerRadialParams D cert hmst) C).n) :
    Fin (macroFreeWeightedGraph D cert hmst).k :=
  outerStateEquiv D cert hmst (.ord (blockStateEquiv (outerRadialParams D cert hmst) C i).val)

theorem ordinaryBlockEmbed_injective (C : Fin (outerRadialParams D cert hmst).numBlocks) :
    Function.Injective (ordinaryBlockEmbed D cert hmst C) := by
  intro i j hij
  apply (blockStateEquiv (outerRadialParams D cert hmst) C).injective
  apply Subtype.ext
  exact AugState.ord.inj ((outerStateEquiv D cert hmst).injective hij)

theorem ordinaryBlockEmbed_range
    (B : Fin (augNumBlocks D cert hmst))
    (x : StateVertex (outerRadialParams D cert hmst))
    (hx : augBlockOf D cert hmst (.ord x) = B)
    (v : Fin (macroFreeWeightedGraph D cert hmst).k) :
    augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm v) = B ↔
      ∃ i, ordinaryBlockEmbed D cert hmst ((outerRadialParams D cert hmst).blockOf x) i = v := by
  let P := outerRadialParams D cert hmst
  let eqv := outerStateEquiv D cert hmst
  constructor
  · intro hv
    have hblk := (augBlockOf_eq_iff D cert hmst (.ord x) (eqv.symm v)).mp (hx.trans hv.symm)
    obtain ⟨y,hy,hxy⟩ := (augInSameBlock_ord_iff D cert hmst x (eqv.symm v)).mp hblk
    have hyC : P.blockOf y = P.blockOf x :=
      (P.blockOf_eq_iff y x).mpr (P.inSameBlock_symm hxy)
    let i := (blockStateEquiv P (P.blockOf x)).symm ⟨y,hyC⟩
    refine ⟨i, ?_⟩
    change eqv (.ord (blockStateEquiv P (P.blockOf x) i).val) = v
    rw [show (blockStateEquiv P (P.blockOf x) i).val = y from
      congrArg Subtype.val ((blockStateEquiv P (P.blockOf x)).apply_symm_apply ⟨y,hyC⟩)]
    rw [← hy]
    exact eqv.apply_symm_apply v
  · rintro ⟨i,rfl⟩
    change augBlockOf D cert hmst (eqv.symm (eqv (.ord (blockStateEquiv P (P.blockOf x) i).val))) = B
    rw [Equiv.symm_apply_apply]
    have hi := (blockStateEquiv P (P.blockOf x) i).property
    have hir := (P.blockOf_eq_iff _ x).mp hi
    exact ((augBlockOf_eq_iff D cert hmst _ (.ord x)).mpr
      ((augInSameBlock_ord_ord_iff D cert hmst _ x).mpr hir)).trans hx

/-- Instantiate the actual tree/scatter closure for an ordinary augmented block,
using the MST table supplied by the actual block-MST construction. -/
noncomputable def ordinaryEmbeddedTreeBlock
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (B : Fin (augNumBlocks D cert hmst))
    (x : StateVertex (outerRadialParams D cert hmst))
    (hx : augBlockOf D cert hmst (.ord x) = B) :
    EmbeddedTreeBlock (macroFreeWeightedGraph D cert hmst)
      (fun v => augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm v) = B) := by
  let P := outerRadialParams D cert hmst
  let C := P.blockOf x
  let eqv := outerStateEquiv D cert hmst
  refine {
    graph := blockMultigraph P C
    tree := trees C
    isMST := hmstTrees C
    root := ⟨0, blockSize_pos P C⟩
    embed := ordinaryBlockEmbed D cert hmst C
    injective := ordinaryBlockEmbed_injective D cert hmst C
    range_iff := ordinaryBlockEmbed_range D cert hmst B x hx
    local_arc := ?_
    internal_arc := ?_ }
  · intro i j e he
    apply (macroFreeWeightedGraph_mem D cert hmst
      (.ord (blockStateEquiv P C i).val) (.ord (blockStateEquiv P C j).val)
      ((blockMultigraph P C).w e)).mpr
    refine ⟨.ord (.intrastate (blockOriginalEdge P C e)), ?_, rfl, ?_⟩
    · exact ⟨_,_,rfl,rfl,blockEdgeStep_hasArc P C i j e he⟩
    · exact blockOriginalEdge_weight P C e
  · intro u v w hu hv he
    obtain ⟨i,hi⟩ := (ordinaryBlockEmbed_range D cert hmst B x hx u).mp hu
    obtain ⟨j,hj⟩ := (ordinaryBlockEmbed_range D cert hmst B x hx v).mp hv
    subst u
    subst v
    have hsi : eqv.symm (ordinaryBlockEmbed D cert hmst C i) = .ord (blockStateEquiv P C i).val :=
      eqv.symm_apply_apply _
    have hsj : eqv.symm (ordinaryBlockEmbed D cert hmst C j) = .ord (blockStateEquiv P C j).val :=
      eqv.symm_apply_apply _
    have hbi : augBlockOf D cert hmst (.ord (blockStateEquiv P C i).val) = B :=
      (congrArg (augBlockOf D cert hmst) hsi).symm.trans hu
    have hbj : augBlockOf D cert hmst (.ord (blockStateEquiv P C j).val) = B :=
      (congrArg (augBlockOf D cert hmst) hsj).symm.trans hv
    have hedge := (macroFreeWeightedGraph_mem D cert hmst
      (.ord (blockStateEquiv P C i).val) (.ord (blockStateEquiv P C j).val) w).mp he
    obtain ⟨k,ha,hnm,hw⟩ := hedge
    have hsame := (augBlockOf_eq_iff D cert hmst _ _).mp (hbi.trans hbj.symm)
    obtain ⟨e,rfl⟩ := augInternal_macroFree_kind D cert hmst ha hnm hsame
    obtain ⟨ox,oy,hox,hoy,hord⟩ := ha
    have hox' := AugState.ord.inj hox
    have hoy' := AugState.ord.inj hoy
    subst ox
    subst oy
    obtain ⟨f,hf,hfw⟩ := blockHasArc_edgeStep P C i j e hord
    refine ⟨i,j,f,rfl,rfl,hf,?_⟩
    exact hfw.trans hw.symm

/-- Reversing the global graph leaves each undirected block closure unchanged. -/
noncomputable def ordinaryReverseEmbeddedTreeBlock
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (hmstTrees : ∀ C, (trees C).IsMST)
    (B : Fin (augNumBlocks D cert hmst))
    (x : StateVertex (outerRadialParams D cert hmst))
    (hx : augBlockOf D cert hmst (.ord x) = B) :
    EmbeddedTreeBlock (reverseMacroFreeWeightedGraph D cert hmst)
      (fun v => augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm v) = B) := by
  let N := ordinaryEmbeddedTreeBlock D cert hmst trees hmstTrees B x hx
  refine {
    graph := N.graph
    tree := N.tree
    isMST := N.isMST
    root := N.root
    rooted := N.rooted
    embed := N.embed
    injective := N.injective
    range_iff := N.range_iff
    local_arc := ?_
    internal_arc := ?_ }
  · intro i j e he
    exact (reverseMacroFreeWeightedGraph_transpose D cert hmst (N.embed i) (N.embed j) _).mpr
      (N.local_arc j i e (N.graph.edgeStep_symm he))
  · intro u v w hu hv he
    have hh := (reverseMacroFreeWeightedGraph_transpose D cert hmst u v w).mp he
    obtain ⟨i,j,e,hi,hj,hs,hw⟩ := N.internal_arc v u w hv hu hh
    exact ⟨j,i,e,hj,hi,N.graph.edgeStep_symm hs,hw⟩

end SSSP.Outer
