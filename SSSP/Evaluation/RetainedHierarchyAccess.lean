import SSSP.Evaluation.RetainedHierarchy
import SSSP.Model.ControlPrimitives
import SSSP.Model.RegisterPrimitives

/-! Scalar readers used by the registered evaluator. Bounds are erased safety
certificates; actual child addresses use the returned row-start register and
a counted addition. Gap readers return their signed payload without decoding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
namespace RetainedHierarchy

@[inline] def readChild {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) (position : ℕ)
    (inside : position<(ONH.childOrder node).length) : Comp (Fin ONH.K) :=
  (hierarchy.childStart.read node).bindCertified fun start hstart =>
  (Comp.wordAdd start position).bindCertified fun address haddress =>
    have bound : address<ONH.K := by
      have hs : start=hierarchy.childStart.view node := hstart.trans (OwnedEvalColumn.read_val _ _)
      have safe := hierarchy.child_bounds node
      rw [hierarchy.childCount_spec] at safe
      rw [haddress,Comp.wordAdd_val,hs]
      have hu := hierarchy.childUsed_le
      omega
    hierarchy.childIds.read ⟨address,bound⟩

theorem readChild_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) (position : ℕ)
    (inside : position<(ONH.childOrder node).length) :
    (hierarchy.readChild node position inside).cost=9 := by
  simp only [readChild,Comp.bindCertified_cost,OwnedEvalColumn.read_cost,Comp.wordAdd_cost]

theorem readChild_val {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) (position : ℕ)
    (inside : position<(ONH.childOrder node).length) :
    (hierarchy.readChild node position inside).val=(ONH.childOrder node)[position] := by
  simp only [readChild,Comp.bindCertified_val,OwnedEvalColumn.read_val,Comp.wordAdd_val]
  exact hierarchy.child_spec node position inside

@[inline] def readGapAfter {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (child : Fin ONH.K) : Comp Comp.SignedReal :=
  Comp.bind (hierarchy.gapPositive.read child) fun positive =>
  Comp.bind (hierarchy.gapNegative.read child) fun negative =>Comp.pure (positive,negative)

theorem readGapAfter_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (child : Fin ONH.K) :
    (hierarchy.readGapAfter child).cost=8 := by
  simp only [readGapAfter,Comp.bind_cost',OwnedEvalColumn.read_cost,Comp.pure_cost]

theorem readGapAfter_denote {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) (position : ℕ)
    (inside : position+1<(ONH.childOrder node).length) :
    ((hierarchy.readGapAfter ((ONH.childOrder node)[position]'(by omega))).val).val=ONH.gap node position := by
  simp only [readGapAfter,Comp.bind_val',OwnedEvalColumn.read_val,Comp.pure_val,Comp.SignedReal.val]
  exact hierarchy.gap_spec node position inside

@[inline] def readNu {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) : Comp Comp.SignedReal :=
  Comp.bind (hierarchy.nuPositive.read node) fun positive=>
  Comp.bind (hierarchy.nuNegative.read node) fun negative=>Comp.pure (positive,negative)

theorem readNu_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) :
    (hierarchy.readNu node).cost=8 := by
  simp only [readNu,Comp.bind_cost',OwnedEvalColumn.read_cost,Comp.pure_cost]

theorem readNu_denote {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) :
    (hierarchy.readNu node).val.val=ONH.nu node := by
  simp only [readNu,Comp.bind_val',OwnedEvalColumn.read_val,Comp.pure_val,Comp.SignedReal.val]
  exact hierarchy.nu_spec node

@[inline] def readSize {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) : Comp Comp.SignedReal :=
  Comp.bind (hierarchy.sizePositive.read node) fun positive=>
  Comp.bind (hierarchy.sizeNegative.read node) fun negative=>Comp.pure (positive,negative)

theorem readSize_cost {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) :
    (hierarchy.readSize node).cost=8 := by
  simp only [readSize,Comp.bind_cost',OwnedEvalColumn.read_cost,Comp.pure_cost]

theorem readSize_denote {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {capacity : ℕ} {live : List (ScalarSpan capacity)}
    (hierarchy : RetainedHierarchy ONH capacity live) (node : Fin ONH.K) :
    (hierarchy.readSize node).val.val=ONH.S node := by
  simp only [readSize,Comp.bind_val',OwnedEvalColumn.read_val,Comp.pure_val,Comp.SignedReal.val]
  exact hierarchy.size_spec node

end RetainedHierarchy
end SSSP.Evaluation
