import SSSP.Local.RetainedCorridorAdvance
import SSSP.Local.RetainedCorridorCandidateWitness

/-! Each returned scalar comes from the executed parent-edge read/selection.
This existential certificate is erased; it performs no additional graph read. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem advanceCorridorMaximum_data (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) :
    (∃edge : CorridorCandidate G,edge.child=x ∧edge.ParentWitness input ∧
      (rootedOfTree T root).parent x=some (advanceCorridorMaximum input x y best different).val.left ∧
      (advanceCorridorMaximum input x y best different).val.right=y ∧
      (advanceCorridorMaximum input x y best different).val.crossedWeight=edge.weight ∧
      (advanceCorridorMaximum input x y best different).val.best=(chooseCorridorCandidate best edge).val) ∨
    (∃edge : CorridorCandidate G,edge.child=y ∧edge.ParentWitness input ∧
      (rootedOfTree T root).parent y=some (advanceCorridorMaximum input x y best different).val.right ∧
      (advanceCorridorMaximum input x y best different).val.left=x ∧
      (advanceCorridorMaximum input x y best different).val.crossedWeight=edge.weight ∧
      (advanceCorridorMaximum input x y best different).val.best=(chooseCorridorCandidate best edge).val) :=by
  by_cases higher : (rootedOfTree T root).depth y≤(rootedOfTree T root).depth x
  · have nonroot:=rootedDepth_nonroot_of_ge T root x y different higher
    let edge:=(readOwnerParentCandidate input x nonroot).val
    have shape : (advanceCorridorMaximum input x y best different).val=
        ⟨(readOwnerParentNonroot input x nonroot).val,y,(chooseCorridorCandidate best edge).val,edge.weight⟩ :=by
      unfold advanceCorridorMaximum
      simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,input.readDepth_spec,higher,
        decide_true,↓reduceDIte,Comp.bind_val',Comp.invoke_val,Comp.pure_val]
      rfl
    left
    refine ⟨edge,readOwnerParentCandidate_child input x nonroot,readOwnerParentCandidate_witness input x nonroot,?_⟩
    rw [shape]
    exact ⟨readOwnerParentNonroot_val input x nonroot,rfl,rfl,rfl⟩
  · have order : (rootedOfTree T root).depth x≤(rootedOfTree T root).depth y:=Nat.le_of_lt (Nat.lt_of_not_ge higher)
    have nonroot:=rootedDepth_nonroot_of_ge T root y x (Ne.symm different) order
    let edge:=(readOwnerParentCandidate input y nonroot).val
    have shape : (advanceCorridorMaximum input x y best different).val=
        ⟨x,(readOwnerParentNonroot input y nonroot).val,(chooseCorridorCandidate best edge).val,edge.weight⟩ :=by
      unfold advanceCorridorMaximum
      simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,input.readDepth_spec,higher,
        decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_val',Comp.invoke_val,Comp.pure_val]
      rfl
    right
    refine ⟨edge,readOwnerParentCandidate_child input y nonroot,readOwnerParentCandidate_witness input y nonroot,?_⟩
    rw [shape]
    exact ⟨readOwnerParentNonroot_val input y nonroot,rfl,rfl,rfl⟩

 theorem advanceCorridorMaximum_witness (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) (valid : best.ParentWitness input) :
    (advanceCorridorMaximum input x y best different).val.best.ParentWitness input :=by
  rcases advanceCorridorMaximum_data input x y best different with
    ⟨edge,child,edgeValid,parent,fixed,weight,chosen⟩|⟨edge,child,edgeValid,parent,fixed,weight,chosen⟩ <;>
    rw [chosen] <;> exact chooseCorridorCandidate_witness input best edge valid edgeValid

end SSSP.Local
