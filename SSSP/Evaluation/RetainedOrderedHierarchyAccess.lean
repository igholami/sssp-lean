import SSSP.Evaluation.RetainedOrderedHierarchy
import SSSP.Model.RegisterPrimitives

/-! Readers for normalization's physical input. The default connection
constant is two. Its height threshold therefore uses two additions on the
retained signed payload, without multiplying or decoding a real register.
The denotation below appears only in theorem statements and proofs. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
namespace RetainedOrderedHierarchy

@[inline] def readHeight {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) : Comp Comp.SignedReal :=
  Comp.bind (input.heightPositive.read node) fun positive=>
  Comp.bind (input.heightNegative.read node) fun negative=>Comp.pure (positive,negative)

theorem readHeight_cost {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) :
    (input.readHeight node).cost=8 := by
  simp only [readHeight,Comp.bind_cost',OwnedEvalColumn.read_cost,Comp.pure_cost]

theorem readHeight_denote {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) :
    (input.readHeight node).val.val=H.height node := by
  simp only [readHeight,Comp.bind_val',OwnedEvalColumn.read_val,Comp.pure_val,Comp.SignedReal.val]
  exact input.height_spec node

@[inline] noncomputable def readThreshold {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) : Comp Comp.SignedReal :=
  Comp.bind (input.readHeight node) fun height=>
  Comp.bind (Comp.realAdd height.1 height.1) fun positive=>
  Comp.bind (Comp.realAdd height.2 height.2) fun negative=>Comp.pure (positive,negative)

theorem readThreshold_cost {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) :
    (input.readThreshold node).cost=10 := by
  simp only [readThreshold,Comp.bind_cost',readHeight_cost,Comp.realAdd_cost,Comp.pure_cost]

theorem readThreshold_denote {phys : Multigraph} {D : StateGraph phys}
    {H : OrderedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (input : RetainedOrderedHierarchy H capacity live) (node : Fin H.K) :
    (input.readThreshold node).val.val=H.c0*H.height node := by
  have value := input.readHeight_denote node
  simp only [readThreshold,Comp.bind_val',Comp.realAdd_val,Comp.pure_val,Comp.SignedReal.val]
  rw [input.c0_two]
  change (input.readHeight node).val.1+(input.readHeight node).val.1-
    ((input.readHeight node).val.2+(input.readHeight node).val.2)=2*H.height node
  change (input.readHeight node).val.1-(input.readHeight node).val.2=H.height node at value
  linarith

end RetainedOrderedHierarchy
end SSSP.Evaluation
