import SSSP.Evaluation.ChildOrder
import SSSP.Primitives.RetainedScalarArray

/-! Consumer ABI for an actually produced ordered normalized hierarchy.
All numerical tables are owned scalar columns. Specifications are erased
views of those columns; this interface does not allocate arrays by evaluating
hierarchy callbacks. Gap payloads remain two real registers throughout. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

structure OwnedEvalColumn (capacity : ℕ) (live : List (ScalarSpan capacity))
    (α : Type) (n : ℕ) where
  table : RetainedScalarArray capacity α n
  owned : ScalarArrayOwnership live table

namespace OwnedEvalColumn

def view {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (column : OwnedEvalColumn capacity live α n) (i : Fin n) : α :=
  column.table.cells[i.val]'(by rw [column.table.size_eq];exact i.isLt)

@[inline] def read {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (column : OwnedEvalColumn capacity live α n) (i : Fin n) : Comp α :=
  readRetainedScalar column.table column.owned i

theorem read_val {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (column : OwnedEvalColumn capacity live α n) (i : Fin n) :
    (column.read i).val=column.view i := readRetainedScalar_val _ _ _

theorem read_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)} {α : Type}
    (column : OwnedEvalColumn capacity live α n) (i : Fin n) :
    (column.read i).cost=4 := readRetainedScalar_cost _ _ _

end OwnedEvalColumn

structure RetainedHierarchy {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (capacity : ℕ) (live : List (ScalarSpan capacity)) where
  arena : ScalarArena capacity
  bounded : ∀ span∈live,span.limit≤arena.cursor
  disjoint : live.Pairwise ScalarSpan.Disjoint
  nodeWord : ℕ
  nodeWord_eq : nodeWord=ONH.K
  stateWord : ℕ
  stateWord_eq : stateWord=D.N
  rootCount : ℕ
  rootCount_le : rootCount≤ONH.K
  childUsed : ℕ
  childUsed_le : childUsed≤ONH.K
  parent : OwnedEvalColumn capacity live ℕ ONH.K
  depth : OwnedEvalColumn capacity live ℕ ONH.K
  internal : OwnedEvalColumn capacity live Bool ONH.K
  nuPositive : OwnedEvalColumn capacity live ℝ ONH.K
  nuNegative : OwnedEvalColumn capacity live ℝ ONH.K
  sizePositive : OwnedEvalColumn capacity live ℝ ONH.K
  sizeNegative : OwnedEvalColumn capacity live ℝ ONH.K
  representative : OwnedEvalColumn capacity live (Fin D.N) ONH.K
  leaf : OwnedEvalColumn capacity live (Fin ONH.K) D.N
  leafPos : OwnedEvalColumn capacity live (Fin D.N) D.N
  posLeaf : OwnedEvalColumn capacity live (Fin D.N) D.N
  leafLo : OwnedEvalColumn capacity live ℕ ONH.K
  leafHi : OwnedEvalColumn capacity live ℕ ONH.K
  childStart : OwnedEvalColumn capacity live ℕ ONH.K
  childCount : OwnedEvalColumn capacity live ℕ ONH.K
  childIds : OwnedEvalColumn capacity live (Fin ONH.K) ONH.K
  childIndex : OwnedEvalColumn capacity live ℕ ONH.K
  roots : OwnedEvalColumn capacity live (Fin ONH.K) ONH.K
  gapPositive : OwnedEvalColumn capacity live ℝ ONH.K
  gapNegative : OwnedEvalColumn capacity live ℝ ONH.K
  parent_spec : ∀ u,parent.view u=match ONH.forest.parent u with | none=>0 | some p=>p.val+1
  depth_spec : ∀ u,depth.view u=ONH.forest.depth u
  internal_spec : ∀ u,internal.view u=ONH.isInternal u
  nu_spec : ∀ u,nuPositive.view u-nuNegative.view u=ONH.nu u
  size_spec : ∀ u,sizePositive.view u-sizeNegative.view u=ONH.S u
  representative_spec : ∀ u,representative.view u=ONH.rep u
  leaf_spec : ∀ x,leaf.view x=ONH.leaf x
  leafPos_spec : ∀ x,leafPos.view x=ONH.leafPos x
  posLeaf_spec : ∀ x,posLeaf.view x=ONH.posLeaf x
  leafLo_spec : ∀ u,leafLo.view u=ONH.leafLo u
  leafHi_spec : ∀ u,leafHi.view u=ONH.leafHi u
  childCount_spec : ∀ u,childCount.view u=(ONH.childOrder u).length
  child_bounds : ∀ u,childStart.view u+childCount.view u≤childUsed
  child_spec : ∀ u t (ht : t<(ONH.childOrder u).length),
    childIds.view ⟨childStart.view u+t,by have h:=child_bounds u;rw [childCount_spec] at h;omega⟩=
      (ONH.childOrder u)[t]
  childIndex_spec : ∀ u c,ONH.forest.parent c=some u →
    childIndex.view c=(ONH.childOrder u).idxOf c
  roots_count : rootCount=ONH.rootOrder.length
  roots_spec : ∀ t (ht : t<rootCount),roots.view ⟨t,by omega⟩=
    ONH.rootOrder[t]'(by rw [←roots_count];exact ht)
  gap_spec : ∀ u t (ht : t+1<(ONH.childOrder u).length),
    let child := (ONH.childOrder u)[t]'(by omega)
    gapPositive.view child-gapNegative.view child=ONH.gap u t
  columns_disjoint :
    [parent.table.span,depth.table.span,internal.table.span,nuPositive.table.span,nuNegative.table.span,sizePositive.table.span,sizeNegative.table.span,
      representative.table.span,leaf.table.span,leafPos.table.span,posLeaf.table.span,
      leafLo.table.span,leafHi.table.span,childStart.table.span,childCount.table.span,
      childIds.table.span,childIndex.table.span,roots.table.span,gapPositive.table.span,
      gapNegative.table.span].Pairwise ScalarSpan.Disjoint

end SSSP.Evaluation
