import SSSP.Local.RetainedCorridorTotalsStepValue
import SSSP.Local.RetainedCorridorWalkDepthCost
import SSSP.Local.RetainedCorridorLowestAncestor
import SSSP.Local.RetainedCorridorRemainingEdges
import SSSP.Local.RetainedCorridorCandidateCanonical
import SSSP.Local.CorridorMaximumSpecification

/-! Exact mathematical maximum/tie and length of the actual combined walk.
The deepest common ancestor and remaining sets are erased proof parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

private theorem totals_stop_spec (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (fuel : ℕ) (x a : Fin G.n) (best : CorridorCandidate G.toMultigraph) (total : ℝ)
    (ax : (rootedOfTree T root).IsAncestor a x) (lowest : CorridorLowest (rootedOfTree T root) a x x) :
    CorridorMaximum G.toMultigraph (walkCorridorTotals input fuel x x best total).val.best.id
      (insert best.id (corridorRemainingEdges T a x x)) ∧
    (walkCorridorTotals input fuel x x best total).val.length=total+D_T T x a+D_T T x a :=by
  have same:=corridorLowest_meeting _ a x ax lowest
  subst a
  rw [(walkCorridorTotals_refl input fuel x best total).1]
  simp only [corridorRemainingEdges,treePath_self,Multigraph.Walk.edgeList,List.toFinset_nil,
    Finset.union_self,Finset.insert_empty,D_T_self,add_zero]
  exact ⟨corridorMaximum_singleton _,by trivial⟩

 theorem walkCorridorTotals_spec_ancestor (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live) :
    ∀fuel (x y a : Fin G.n) (best : CorridorCandidate G.toMultigraph) (total : ℝ),
    (rootedOfTree T root).IsAncestor a x→(rootedOfTree T root).IsAncestor a y→
    CorridorLowest (rootedOfTree T root) a x y→corridorDepthBudget (rootedOfTree T root) a x y≤fuel→
    CorridorMaximum G.toMultigraph (walkCorridorTotals input fuel x y best total).val.best.id
      (insert best.id (corridorRemainingEdges T a x y)) ∧
    (walkCorridorTotals input fuel x y best total).val.length=total+D_T T x a+D_T T y a :=by
  intro fuel
  induction fuel with
  | zero=>
      intro x y a best total ax ay lowest enough
      have budget : corridorDepthBudget (rootedOfTree T root) a x y=0:=Nat.eq_zero_of_le_zero enough
      have same:=corridorDepthBudget_zero _ a x y ax ay budget
      subst y
      exact totals_stop_spec input 0 x a best total ax lowest
  | succ fuel ih=>
      intro x y a best total ax ay lowest enough
      by_cases different : x≠y
      · let next:=(advanceCorridorMaximum input x y best different).val
        have ancestors:=advanceCorridorMaximum_ancestor input x y best different a ax ay
        have nextLowest:=advanceCorridorMaximum_lowest input x y best different a lowest
        have drop:=advanceCorridorMaximum_depth_drop input x y best different
        have nx:=ancestors.1.1
        have ny:=ancestors.2.1
        change (rootedOfTree T root).depth a≤(rootedOfTree T root).depth next.left at nx
        change (rootedOfTree T root).depth a≤(rootedOfTree T root).depth next.right at ny
        have budgetDrop : corridorDepthBudget (rootedOfTree T root) a next.left next.right+1=
            corridorDepthBudget (rootedOfTree T root) a x y :=by
          change (rootedOfTree T root).depth next.left+(rootedOfTree T root).depth next.right-
            2*(rootedOfTree T root).depth a+1=
            (rootedOfTree T root).depth x+(rootedOfTree T root).depth y-2*(rootedOfTree T root).depth a
          change (rootedOfTree T root).depth next.left+(rootedOfTree T root).depth next.right+1=
            (rootedOfTree T root).depth x+(rootedOfTree T root).depth y at drop
          have dx:=ax.1
          have dy:=ay.1
          omega
        have nextEnough : corridorDepthBudget (rootedOfTree T root) a next.left next.right≤fuel:=by omega
        have result:=ih next.left next.right a next.best (total+next.crossedWeight)
          ancestors.1 ancestors.2 nextLowest nextEnough
        obtain ⟨edge,edges,chosen,length⟩:=advanceCorridorMaximum_remaining input x y best different a ax ay
        change corridorRemainingEdges T a x y=insert edge.id (corridorRemainingEdges T a next.left next.right) at edges
        change next.best=(chooseCorridorCandidate best edge).val at chosen
        change D_T T x a+D_T T y a=next.crossedWeight+(D_T T next.left a+D_T T next.right a) at length
        rw [walkCorridorTotals_succ_val input fuel x y best total different]
        change CorridorMaximum G.toMultigraph (walkCorridorTotals input fuel next.left next.right next.best
          (total+next.crossedWeight)).val.best.id (insert best.id (corridorRemainingEdges T a x y)) ∧_
        constructor
        · rw [edges]
          have inserted : insert next.best.id (corridorRemainingEdges T a next.left next.right)=
              insert (betterCorridorEdge G.toMultigraph best.id edge.id) (corridorRemainingEdges T a next.left next.right) :=by
            rw [chosen,chooseCorridorCandidate_id]
          have maximum:=result.1
          rw [inserted] at maximum
          exact corridorMaximum_merge best.id edge.id _ _ maximum
        · linarith only [result.2,length]
      · have same : x=y:=not_not.mp different
        subst y
        exact totals_stop_spec input (fuel+1) x a best total ax lowest

end SSSP.Local
