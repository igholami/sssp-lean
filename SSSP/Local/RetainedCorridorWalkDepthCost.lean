import SSSP.Local.RetainedCorridorWalk
import SSSP.Local.RetainedCorridorAdvanceGeometry

/-! Sharp progress accounting relative to a common ancestor. This depth
quantity is solely a mathematical potential, never computed by the walker. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
attribute [local irreducible] advanceCorridorMaximum readOwnerParentCandidate chooseCorridorCandidate
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

def corridorDepthBudget {n : ℕ} (F : RootedTree n) (a x y : Fin n) : ℕ:=F.depth x+F.depth y-2*F.depth a

 theorem corridorDepthBudget_zero {n : ℕ} (F : RootedTree n) (a x y : Fin n)
    (ax : F.IsAncestor a x) (ay : F.IsAncestor a y) (zero : corridorDepthBudget F a x y=0) : x=y :=by
  have dx:=ax.1
  have dy:=ay.1
  unfold corridorDepthBudget at zero
  have xEq : a=x:=F.isAncestor_of_eq_depth ax (F.isAncestor_refl x) (by omega)
  have yEq : a=y:=F.isAncestor_of_eq_depth ay (F.isAncestor_refl y) (by omega)
  exact xEq.symm.trans yEq

 theorem walkCorridorMaximum_cost_ancestor (input : RetainedMSTSelectionInput G T root capacity live) :
    ∀fuel (x y a : Fin G.n) (best : CorridorCandidate G),
      (rootedOfTree T root).IsAncestor a x→(rootedOfTree T root).IsAncestor a y→
      corridorDepthBudget (rootedOfTree T root) a x y≤fuel→
      (walkCorridorMaximum input fuel x y best).cost≤
        43*corridorDepthBudget (rootedOfTree T root) a x y+2 :=by
  intro fuel
  induction fuel with
  | zero=>
      intro x y a best ax ay enough
      have budget : corridorDepthBudget (rootedOfTree T root) a x y=0:=Nat.eq_zero_of_le_zero enough
      have same:=corridorDepthBudget_zero _ a x y ax ay budget
      subst y
      rw [(walkCorridorMaximum_refl input 0 x best).2]
      omega
  | succ fuel ih=>
      intro x y a best ax ay enough
      by_cases different : x≠y
      · have wordNe : x.val≠y.val:=fun same=>different (Fin.ext same)
        let next:=(advanceCorridorMaximum input x y best different).val
        have nextAncestors:=advanceCorridorMaximum_ancestor input x y best different a ax ay
        have drop:=advanceCorridorMaximum_depth_drop input x y best different
        have dx:=ax.1
        have dy:=ay.1
        have nx:=nextAncestors.1.1
        have ny:=nextAncestors.2.1
        change (rootedOfTree T root).depth a≤(rootedOfTree T root).depth next.left at nx
        change (rootedOfTree T root).depth a≤(rootedOfTree T root).depth next.right at ny
        have budgetDrop : corridorDepthBudget (rootedOfTree T root) a next.left next.right+1=
            corridorDepthBudget (rootedOfTree T root) a x y :=by
          change (rootedOfTree T root).depth next.left+(rootedOfTree T root).depth next.right-
            2*(rootedOfTree T root).depth a+1=
            (rootedOfTree T root).depth x+(rootedOfTree T root).depth y-2*(rootedOfTree T root).depth a
          change (rootedOfTree T root).depth next.left+(rootedOfTree T root).depth next.right+1=
            (rootedOfTree T root).depth x+(rootedOfTree T root).depth y at drop
          omega
        have nextEnough : corridorDepthBudget (rootedOfTree T root) a next.left next.right≤fuel:=by omega
        have tail:=ih next.left next.right a next.best nextAncestors.1 nextAncestors.2 nextEnough
        have step:=advanceCorridorMaximum_cost input x y best different
        rw [walkCorridorMaximum]
        simp only [Comp.bindCertified_cost,Comp.emit_cost,Comp.emit_val,Comp.branchValue_cost,Comp.branchValue_val,
          wordNe,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.bind_cost',Comp.wordZeroGuard_cost,
          Comp.wordZeroGuard_val,Nat.add_one_ne_zero,Comp.wordSub_cost,Comp.wordSub_val,Nat.add_sub_cancel,Comp.invoke_cost]
        change 1+(1+(2+(1+((advanceCorridorMaximum input x y best different).cost+
          (1+(walkCorridorMaximum input fuel next.left next.right next.best).cost)))))≤_
        omega
      · have same : x=y:=not_not.mp different
        subst y
        rw [(walkCorridorMaximum_refl input (fuel+1) x best).2]
        omega

end SSSP.Local
