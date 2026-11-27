import SSSP.Evaluation.Hierarchy
import SSSP.Primitives.RegisterKeyAccess
import SSSP.Model.RegisterPrimitives

/-! Physical evaluator output: emitted and tentative values remain owned
signed-register columns. Mathematical distance views are specification methods;
no execution converts a pair to an opaque real register or maps to EvalOutput. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

structure RegisteredEvalOutput {phys : Multigraph} (D : StateGraph phys)
    (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  emitted : RegisterKeyColumns capacity D.N D.N live
  tentative : RegisterKeyColumns capacity D.N D.N live
  columns_disjoint :
    [emitted.finite.span,emitted.positive.span,emitted.negative.span,emitted.index.span,
      tentative.finite.span,tentative.positive.span,tentative.negative.span,tentative.index.span].Pairwise ScalarSpan.Disjoint

namespace RegisteredEvalOutput

/-- Semantic view only, used in the distance-correctness proposition. -/
def distance {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) : WithTop ℝ :=
  denoteWithTop (output.emitted.entry x).value

/-- Semantic view of the retained tentative register pair. -/
def tentativeDistance {phys : Multigraph} {D : StateGraph phys} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) : WithTop ℝ :=
  denoteWithTop (output.tentative.entry x).value

@[inline] noncomputable def readDistance {phys : Multigraph} {D : StateGraph phys}
    {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) : Comp (Option Comp.SignedReal) :=
  Comp.bind (Comp.invoke fun _=>output.emitted.read x) fun key=>Comp.pure key.value

theorem readDistance_cost {phys : Multigraph} {D : StateGraph phys}
    {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) :
    (output.readDistance x).cost≤22 := by
  have bound := RegisterKeyColumns.read_cost output.emitted x
  simp only [readDistance,Comp.bind_cost',Comp.invoke_cost,Comp.pure_cost,Nat.add_zero]
  omega

@[simp] theorem readDistance_val {phys : Multigraph} {D : StateGraph phys}
    {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) :
    (output.readDistance x).val=(output.emitted.entry x).value := by
  simp only [readDistance,Comp.bind_val',Comp.invoke_val,Comp.pure_val,
    RegisterKeyColumns.read_val]

theorem readDistance_denote {phys : Multigraph} {D : StateGraph phys}
    {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (output : RegisteredEvalOutput D capacity live) (x : Fin D.N) :
    denoteWithTop (output.readDistance x).val=output.distance x := by
  simp only [readDistance,Comp.bind_val',Comp.invoke_val,Comp.pure_val,
    RegisterKeyColumns.read_val,distance]

end RegisteredEvalOutput
end SSSP.Evaluation
