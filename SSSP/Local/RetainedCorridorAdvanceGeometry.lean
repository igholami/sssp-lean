import SSSP.Local.RetainedCorridorAdvance

/-! Erased progress geometry of the actual higher-depth parent step. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem advanceCorridorMaximum_parents (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) :
    ((rootedOfTree T root).parent x=some (advanceCorridorMaximum input x y best different).val.left ∧
      (advanceCorridorMaximum input x y best different).val.right=y ∧
      (rootedOfTree T root).depth y≤(rootedOfTree T root).depth x) ∨
    ((rootedOfTree T root).parent y=some (advanceCorridorMaximum input x y best different).val.right ∧
      (advanceCorridorMaximum input x y best different).val.left=x ∧
      (rootedOfTree T root).depth x≤(rootedOfTree T root).depth y) :=by
  by_cases higher : (rootedOfTree T root).depth y≤(rootedOfTree T root).depth x
  · have nonroot:=rootedDepth_nonroot_of_ge T root x y different higher
    left
    unfold advanceCorridorMaximum
    simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,input.readDepth_spec,higher,
      decide_true,↓reduceDIte,Comp.bind_val',Comp.invoke_val,Comp.pure_val]
    exact ⟨readOwnerParentNonroot_val input x nonroot,trivial,trivial⟩
  · have order : (rootedOfTree T root).depth x≤(rootedOfTree T root).depth y:=Nat.le_of_lt (Nat.lt_of_not_ge higher)
    have nonroot:=rootedDepth_nonroot_of_ge T root y x (Ne.symm different) order
    right
    unfold advanceCorridorMaximum
    simp only [Comp.bindCertified_val,Comp.emit_val,Comp.branchValue_val,input.readDepth_spec,higher,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_val',Comp.invoke_val,Comp.pure_val]
    exact ⟨readOwnerParentNonroot_val input y nonroot,trivial,order⟩

private theorem ancestor_of_higher_parent {n : ℕ} (F : RootedTree n) (a x y p : Fin n)
    (ax : F.IsAncestor a x) (ay : F.IsAncestor a y) (parent : F.parent x=some p)
    (order : F.depth y≤F.depth x) (different : x≠y) : F.IsAncestor a p :=by
  have notSelf : a≠x :=by
    intro same
    have xy : F.IsAncestor x y:=by rw [←same];exact ay
    have equalDepth : F.depth x=F.depth y:=Nat.le_antisymm xy.1 order
    exact different (F.isAncestor_of_eq_depth xy (F.isAncestor_refl y) equalDepth)
  exact F.isAncestor_of_parent_ne parent ax notSelf

 theorem advanceCorridorMaximum_ancestor (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) (a : Fin G.n)
    (ax : (rootedOfTree T root).IsAncestor a x) (ay : (rootedOfTree T root).IsAncestor a y) :
    (rootedOfTree T root).IsAncestor a (advanceCorridorMaximum input x y best different).val.left ∧
      (rootedOfTree T root).IsAncestor a (advanceCorridorMaximum input x y best different).val.right :=by
  rcases advanceCorridorMaximum_parents input x y best different with ⟨parent,right,order⟩|⟨parent,left,order⟩
  · exact ⟨ancestor_of_higher_parent _ a x y _ ax ay parent order different,by rw [right];exact ay⟩
  · exact ⟨by rw [left];exact ax,ancestor_of_higher_parent _ a y x _ ay ax parent order (Ne.symm different)⟩

 theorem advanceCorridorMaximum_depth_drop (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) :
    (rootedOfTree T root).depth (advanceCorridorMaximum input x y best different).val.left+
      (rootedOfTree T root).depth (advanceCorridorMaximum input x y best different).val.right+1=
      (rootedOfTree T root).depth x+(rootedOfTree T root).depth y :=by
  rcases advanceCorridorMaximum_parents input x y best different with ⟨parent,right,order⟩|⟨parent,left,order⟩
  · have relation:=(rootedOfTree T root).depth_parent x _ parent
    rw [right]
    omega
  · have relation:=(rootedOfTree T root).depth_parent y _ parent
    rw [left]
    omega

end SSSP.Local
