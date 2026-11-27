import SSSP.Local.RetainedCorridorCandidate
import SSSP.Local.OwnerCorridorConstruction

/-! Actual cached-register comparison implements exactly the paper's
maximum-weight/minimum-original-ID corridor tie rule. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

 theorem chooseCorridorCandidate_id (left right : CorridorCandidate G) :
    (chooseCorridorCandidate left right).val.id=betterCorridorEdge G left.id right.id :=by
  let pick:=(preferCorridorRight left.weight right.weight left.id.val right.id.val).val
  have classify : pick=true ↔G.w left.id<G.w right.id ∨
      G.w left.id=G.w right.id ∧right.id.val≤left.id.val :=by
    simpa only [pick,left.weight_eq,right.weight_eq] using
      preferCorridorRight_val left.weight right.weight left.id.val right.id.val
  rw [chooseCorridorCandidate_val]
  change (if pick then right else left).id=betterCorridorEdge G left.id right.id
  by_cases selected : pick=true
  · rw [if_pos selected]
    rcases classify.mp selected with strict|⟨same,ids⟩
    · simp only [betterCorridorEdge,strict,↓reduceIte]
    · have nl : ¬G.w left.id<G.w right.id:=by rw [same];exact lt_irrefl _
      have nr : ¬G.w right.id<G.w left.id:=by rw [same];exact lt_irrefl _
      simp only [betterCorridorEdge,nl,nr,↓reduceIte]
      split
      · apply Fin.ext
        omega
      · rfl
  · rw [if_neg selected]
    have nl : ¬G.w left.id<G.w right.id:=fun strict=>selected (classify.mpr (Or.inl strict))
    by_cases strict : G.w right.id<G.w left.id
    · simp only [betterCorridorEdge,nl,strict,↓reduceIte]
    · have same : G.w left.id=G.w right.id:=le_antisymm (le_of_not_gt strict) (le_of_not_gt nl)
      have ids : left.id.val≤right.id.val :=by
        by_contra failure
        have reverse : right.id.val≤left.id.val:=Nat.le_of_lt (Nat.lt_of_not_ge failure)
        exact selected (classify.mpr (Or.inr ⟨same,reverse⟩))
      simp only [betterCorridorEdge,nl,strict,ids,↓reduceIte]

end SSSP.Local
