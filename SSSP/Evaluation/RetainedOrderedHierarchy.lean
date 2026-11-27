import SSSP.Evaluation.RetainedHierarchy

/-! Physical input to retained normalization. Mathematical ancestor and rank
functions of H are used only in proofs. Execution consumes these scalar
columns and the actual link-row count. The default connection constant is2. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

structure RetainedOrderedHierarchy {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  arena : ScalarArena capacity
  bounded : ∀ span∈live,span.limit≤arena.cursor
  disjoint : live.Pairwise ScalarSpan.Disjoint
  nodeWord : ℕ
  nodeWord_eq : nodeWord=H.K
  stateWord : ℕ
  stateWord_eq : stateWord=D.N
  linkWord : ℕ
  linkWord_eq : linkWord=H.links.length
  c0_two : H.c0=2
  parent : OwnedEvalColumn capacity live ℕ H.K
  depth : OwnedEvalColumn capacity live ℕ H.K
  internal : OwnedEvalColumn capacity live Bool H.K
  heightPositive : OwnedEvalColumn capacity live ℝ H.K
  heightNegative : OwnedEvalColumn capacity live ℝ H.K
  leaf : OwnedEvalColumn capacity live (Fin H.K) D.N
  linkSource : OwnedEvalColumn capacity live (Fin D.N) linkWord
  linkTarget : OwnedEvalColumn capacity live (Fin D.N) linkWord
  linkPositive : OwnedEvalColumn capacity live ℝ linkWord
  linkNegative : OwnedEvalColumn capacity live ℝ linkWord
  parent_spec : ∀ u,parent.view u=match H.parent u with | none=>0 | some p=>p.val+1
  depth_spec : ∀ u,depth.view u=H.depth u
  internal_spec : ∀ u,internal.view u=H.isInternal u
  height_spec : ∀ u,heightPositive.view u-heightNegative.view u=H.height u
  leaf_spec : ∀ x,leaf.view x=H.leaf x
  linkSource_spec : ∀ i : Fin linkWord,linkSource.view i=(H.links[i.val]'(by rw [←linkWord_eq];exact i.isLt)).x
  linkTarget_spec : ∀ i : Fin linkWord,linkTarget.view i=(H.links[i.val]'(by rw [←linkWord_eq];exact i.isLt)).y
  linkWeight_spec : ∀ i : Fin linkWord,linkPositive.view i-linkNegative.view i=
    (H.links[i.val]'(by rw [←linkWord_eq];exact i.isLt)).weight
  columns_disjoint :
    [parent.table.span,depth.table.span,internal.table.span,heightPositive.table.span,
      heightNegative.table.span,leaf.table.span,linkSource.table.span,linkTarget.table.span,
      linkPositive.table.span,linkNegative.table.span].Pairwise ScalarSpan.Disjoint

end SSSP.Evaluation
