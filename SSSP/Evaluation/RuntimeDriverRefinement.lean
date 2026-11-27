import SSSP.Evaluation.RuntimeDrivers
import SSSP.Evaluation.RuntimeVisitNodeRefinement

/-! Transport of the paper's evaluator correctness and charging bounds to the
successive-step runtime drivers. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

theorem processRootsRuntime_refines (aux : EvalAux ONH) :
    ∀roots (st : EvalState ONH hN),
      (∀r∈roots,ONH.forest.parent r=none)→Comp.Refines 8
      (processRootsRuntime aux roots st) (processRoots aux roots st) := by
  intro roots
  induction roots with
  | nil =>intro st hroots;exact Comp.Refines.refl (factor :=8) _ (by decide)
  | cons root rest ih =>
    intro st hroots
    have hd :=ONH.forest.depth_root root (hroots root (List.mem_cons_self))
    have hrest : ∀r∈rest,ONH.forest.parent r=none :=fun r hr =>hroots r (List.mem_cons_of_mem _ hr)
    rw [processRootsRuntime,processRoots]
    rw [hd,Nat.sub_zero]
    split_ifs with hp
    · apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
      intro key
      cases hk : key.key with
      | top =>exact ih st hrest
      | coe d0 =>
        apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
        intro expiry
        apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
        intro hi
        apply Comp.Refines.bind (visitNodeRuntime_refines aux _ root d0 hi _ none st)
        exact fun visited =>ih visited hrest
    · exact ih st hrest

theorem evaluateOrderedNormalizedRuntime_refines
    (ONH : OrderedNormalizedHierarchy D) (initOffer : Fin D.N→ WithTop ℝ) :
    Comp.Refines 8 (evaluateOrderedNormalizedRuntime ONH initOffer) (evaluateOrderedNormalized ONH initOffer) := by
  rw [evaluateOrderedNormalizedRuntime,evaluateOrderedNormalized]
  split_ifs with hn
  · exact Comp.Refines.refl (factor :=8) _ (by decide)
  · apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro aux
    apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro initial
    apply Comp.Refines.bind (processRootsRuntime_refines aux _ initial (fun r hr =>(ONH.rootOrder_mem r).mp hr))
    intro final
    exact Comp.Refines.refl (factor :=8) _ (by decide)

theorem evaluateHierarchyRuntime_refines (H : SeededOrderedHierarchy D)
    (hex : H.toOrderedHierarchy.IsExactAnc) (initList : List (Fin D.N×ℝ)) :
    Comp.Refines 8 (evaluateHierarchyRuntime H hex initList) (evaluateHierarchy H hex initList) := by
  rw [evaluateHierarchyRuntime,evaluateHierarchy]
  apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
  intro offers
  apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
  intro normalized
  apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
  intro ordered
  exact evaluateOrderedNormalizedRuntime_refines ordered offers

theorem clippedCellLoopRuntime_refines (aux : EvalAux ONH) (root : Fin ONH.K) (hr : ONH.forest.parent root=none) (q : ℝ) (J : ℕ)
    (offers : Fin J→List (Fin D.N×ℝ)) (j : ℕ) (lo : ℝ) (st : EvalState ONH hN) :
    Comp.Refines 8 (clippedCellLoopRuntime aux root hr q J offers j lo st)
      (clippedCellLoop aux root q J offers j lo st) := by
  rw [clippedCellLoopRuntime,clippedCellLoop]
  rw [ONH.forest.depth_root root hr,Nat.sub_zero]
  split_ifs with hj
  · apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro posted
    apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro nextLo
    apply Comp.Refines.bind (visitNodeRuntime_refines aux _ root lo nextLo ⊤ none posted)
    intro visited
    exact clippedCellLoopRuntime_refines aux root hr q J offers (j+1) nextLo visited
  · exact Comp.Refines.refl (factor :=8) _ (by decide)
termination_by J-j

theorem evalClippedRootRuntime_refines
    (ONH : OrderedNormalizedHierarchy D) (root : Fin ONH.K) (hr : ONH.forest.parent root=none) (q : ℝ) (J : ℕ)
    (initOffer : Fin D.N→WithTop ℝ) (offers : Fin J→List (Fin D.N×ℝ)) :
    Comp.Refines 8 (evalClippedRootRuntime ONH root hr q J initOffer offers)
      (evalClippedRoot ONH root q J initOffer offers) := by
  rw [evalClippedRootRuntime,evalClippedRoot]
  split_ifs with hn
  · exact Comp.Refines.refl (factor :=8) _ (by decide)
  · apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro aux
    apply Comp.Refines.bind (Comp.Refines.refl (factor :=8) _ (by decide))
    intro initial
    apply Comp.Refines.bind (clippedCellLoopRuntime_refines aux root hr q J offers 0 0 initial)
    intro final
    exact Comp.Refines.refl (factor :=8) _ (by decide)
end SSSP.Evaluation
