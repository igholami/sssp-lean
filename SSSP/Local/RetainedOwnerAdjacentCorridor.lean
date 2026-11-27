import SSSP.Local.RetainedOwnerComponentCorridor

/-! Actual one-edge corridors between adjacent pivots. The returned Option
aliases already tested parent/pivot flags and is immediately dispatched. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] noncomputable def buildAdjacentCorridor (input : RetainedMSTSelectionInput G T root capacity live)
    (marked : RetainedScalarArray capacity Bool G.n) (owned : ScalarArrayOwnership live marked)
    (child : Fin G.n) : Comp (Option (ComponentCorridor G)) :=
  (readOwnerParent input child).bindCertified fun parent parent_eq=>
  (Comp.branchValue parent).bindCertified fun decoded decoded_eq=>
    match found : decoded with
    | none=>Comp.pure none
    | some p=>
      have actual : (rootedOfTree T root).parent child=some p :=by
        rw [←readOwnerParent_val input child,←parent_eq]
        have same : some p=parent:=decoded_eq
        exact same.symm
      have nonroot : child≠root :=by
        intro same
        subst child
        have noParent : (rootedOfTree T root).parent root=none:=(treeParent_eq_none_iff T root root).mpr rfl
        rw [noParent] at actual
        contradiction
      Comp.bind (readRetainedScalar marked owned child) fun childBit=>
      Comp.bind (readRetainedScalar marked owned p) fun parentBit=>
      Comp.bind (Comp.branchValue childBit) fun childPivot=>
        if childPivot then
          Comp.bind (Comp.branchValue parentBit) fun parentPivot=>
            if parentPivot then
              Comp.bind (Comp.invoke fun _=>readOwnerParentCandidate input child nonroot) fun edge=>
                Comp.pure (some ⟨child,p,edge,edge.weight⟩)
            else Comp.pure none
        else Comp.pure none

 theorem buildAdjacentCorridor_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (marked : RetainedScalarArray capacity Bool G.n) (owned : ScalarArrayOwnership live marked)
    (child : Fin G.n) : (buildAdjacentCorridor input marked owned child).cost≤29 :=by
  have parent:=readOwnerParent_cost input child
  unfold buildAdjacentCorridor
  simp only [Comp.bindCertified_cost,Comp.branchValue_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bind_cost',readRetainedScalar_cost,Comp.branchValue_cost]
    split
    · simp only [Comp.bind_cost',Comp.branchValue_cost]
      split
      · simp only [Comp.bind_cost',Comp.invoke_cost,readOwnerParentCandidate_cost,Comp.pure_cost];omega
      · simp only [Comp.pure_cost];omega
    · simp only [Comp.pure_cost];omega

end SSSP.Local.RetainedOwnerResidual
