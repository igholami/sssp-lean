import SSSP.Outer.OuterBottleneckSystem
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def certifiedBlockCrossEdges (reverse : Bool) :
    Comp {es : Fin (augNumBlocks D cert hmst) → List (Fin (macroFreeWeightedGraph D cert hmst).k × Fin (macroFreeWeightedGraph D cert hmst).k × ℝ) // es = blockCrossEdges D cert hmst reverse} :=
  ⟨⟨(buildBlockCrossEdges D cert hmst reverse).val,rfl⟩,(buildBlockCrossEdges D cert hmst reverse).trace⟩

noncomputable def retainedForwardSystem
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (es : {es : Fin (augNumBlocks D cert hmst) → List (Fin (macroFreeWeightedGraph D cert hmst).k × Fin (macroFreeWeightedGraph D cert hmst).k × ℝ) // es = blockCrossEdges D cert hmst false}) :
    BlockBottleneckSystem (macroFreeWeightedGraph D cert hmst) :=
  { outerForwardBottleneckSystem D cert hmst trees htrees reps hreps with
    crossEdges := es.val
    cross_mem := by intro B u v w; rw [es.property]; exact (outerForwardBottleneckSystem D cert hmst trees htrees reps hreps).cross_mem B u v w }

noncomputable def retainedReverseSystem
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (es : {es : Fin (augNumBlocks D cert hmst) → List (Fin (macroFreeWeightedGraph D cert hmst).k × Fin (macroFreeWeightedGraph D cert hmst).k × ℝ) // es = blockCrossEdges D cert hmst true}) :
    BlockBottleneckSystem (reverseMacroFreeWeightedGraph D cert hmst) :=
  { outerReverseBottleneckSystem D cert hmst trees htrees reps hreps with
    crossEdges := es.val
    cross_mem := by intro B u v w; rw [es.property]; exact (outerReverseBottleneckSystem D cert hmst trees htrees reps hreps).cross_mem B u v w }

@[simp] theorem retainedForwardSystem_eq
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (es : {es : Fin (augNumBlocks D cert hmst) → List (Fin (macroFreeWeightedGraph D cert hmst).k × Fin (macroFreeWeightedGraph D cert hmst).k × ℝ) // es = blockCrossEdges D cert hmst false}) :
    retainedForwardSystem D cert hmst trees htrees reps hreps es = outerForwardBottleneckSystem D cert hmst trees htrees reps hreps := by
  rcases es with ⟨es,he⟩
  subst es
  rfl

@[simp] theorem retainedReverseSystem_eq
    (trees : ∀ C, SpanningTree (blockMultigraph (outerRadialParams D cert hmst) C))
    (htrees : ∀ C, (trees C).IsMST)
    (reps : Fin (augNumBlocks D cert hmst) → Fin (macroFreeWeightedGraph D cert hmst).k)
    (hreps : ∀ B, outerBlockOfIndex D cert hmst (reps B) = B)
    (es : {es : Fin (augNumBlocks D cert hmst) → List (Fin (macroFreeWeightedGraph D cert hmst).k × Fin (macroFreeWeightedGraph D cert hmst).k × ℝ) // es = blockCrossEdges D cert hmst true}) :
    retainedReverseSystem D cert hmst trees htrees reps hreps es = outerReverseBottleneckSystem D cert hmst trees htrees reps hreps := by
  rcases es with ⟨es,he⟩
  subst es
  rfl
end SSSP.Outer
