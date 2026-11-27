import SSSP.Local.RetainedOwnerBoundaryEvent
import SSSP.Local.RetainedOwnerDeletedComponents

/-! The computed boundary events satisfy the paper's two-neighbor lemma.
No cardinality or operation bound is assumed by the production passes. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

 theorem paperBoundary_card (b : ℕ) (component : Fin G.n) :
    (compPivotNeighbors G T (pivotSetA G T b) component).card≤2 :=by
  by_cases missing : component∉pivotSetA G T b
  · exact compPivotNeighbors_card_le_two G T b missing
  · have present : component∈pivotSetA G T b:=not_not.mp missing
    have empty : pivotDeletedComp G T (pivotSetA G T b) component=∅ :=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro other member
      have path:=(Finset.mem_filter.mp member).2
      exact path component (treePath T component other).head_mem_support present
    simp [compPivotNeighbors,empty]

 theorem componentLabel_contains (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (components : ComponentState input) (b : ℕ)
    (marks : ∀v,components.source.markedValue v=true ↔v∈pivotSetA G T b)
    (anchors : ∀v,components.labelValue v=deletedComponentAnchor (rootedOfTree T root) components.source.markedValue v)
    (other : Fin G.n) (notPivot : other∉pivotSetA G T b) :
    other∈pivotDeletedComp G T (pivotSetA G T b) (components.labelValue other) :=by
  have falseBit : components.source.markedValue other=false :=by
    cases value : components.source.markedValue other with
    | false=>rfl
    | true=>exact False.elim (notPivot ((marks other).mp value))
  have path:=deletedComponentAnchor_path_avoids T root components.source.markedValue other falseBit
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro z member present
  have reversed : z∈(treePath T other (deletedComponentAnchor (rootedOfTree T root) components.source.markedValue other)).support :=by
    rw [←anchors other,←treePath_reverse T (components.labelValue other) other,walk_support_reverse_mem]
    exact member
  have zero:=path z reversed
  have one:=(marks z).mpr present
  rw [zero] at one
  contradiction

 theorem boundaryEvent_paper_member (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (components : ComponentState input) (b : ℕ)
    (marks : ∀v,components.source.markedValue v=true ↔v∈pivotSetA G T b)
    (anchors : ∀v,components.labelValue v=deletedComponentAnchor (rootedOfTree T root) components.source.markedValue v)
    (child component pivot : Fin G.n) (event : boundaryEvent input components child=some (component,pivot)) :
    pivot∈compPivotNeighbors G T (pivotSetA G T b) component :=by
  have witness : ∃other,other∉pivotSetA G T b ∧pivot∈pivotSetA G T b ∧
      component=components.labelValue other ∧∃e∈T.edges,G.toMultigraph.EdgeStep other pivot e :=by
    cases parent : (rootedOfTree T root).parent child with
    | none=>simp [boundaryEvent,parent] at event
    | some p=>
        obtain ⟨e,edge,step,_,_,_⟩:=treeParent_some_spec T root child p parent
        by_cases childPivot : components.source.markedValue child=true
        · by_cases parentPivot : components.source.markedValue p=true
          · simp [boundaryEvent,parent,childPivot,parentPivot] at event
          · simp only [boundaryEvent,parent,childPivot,parentPivot,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at event
            rcases event with ⟨rfl,rfl⟩
            refine ⟨p,mt (marks p).mpr parentPivot,(marks child).mp childPivot,rfl,e,edge,?_⟩
            exact G.toMultigraph.edgeStep_symm step
        · by_cases parentPivot : components.source.markedValue p=true
          · simp only [boundaryEvent,parent,childPivot,parentPivot,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at event
            rcases event with ⟨rfl,rfl⟩
            exact ⟨child,mt (marks child).mpr childPivot,(marks pivot).mp parentPivot,rfl,e,edge,step⟩
          · simp [boundaryEvent,parent,childPivot,parentPivot] at event
  obtain ⟨other,missing,present,rfl,e,edge,step⟩:=witness
  apply Finset.mem_filter.mpr
  exact ⟨present,other,componentLabel_contains input components b marks anchors other missing,e,edge,step⟩

end SSSP.Local.RetainedOwnerResidual
