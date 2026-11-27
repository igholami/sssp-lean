import SSSP.External.StaticTreeQueries
import SSSP.Primitives.ParentOrder

/-! Construct the adjacency input consumed by concrete tree-query preprocessing. -/
set_option autoImplicit false
namespace SSSP.External
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem parentChildrenList_val {n : ℕ} (parent : Fin n → Option (Fin n))
    (vs : List (Fin n)) (p : Fin n) :
    (((vs.filterMap fun v => (parent v).map fun q => (q,v)).filter
      fun e => decide (e.1 = p)).map Prod.snd) =
        vs.filter (fun v => decide (parent v = some p)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hp : parent v with
    | none => simp [hp,ih]
    | some q => by_cases he : q = p <;> simp [hp,he,ih]

noncomputable def buildStaticTreeInput {n : ℕ} (F : RootedForest n) :
    Comp (StaticTreeInput F) := by
  let arcs := collectParentArcs F.parent (List.finRange n)
  let adj := buildDirectedAdjacency Prod.fst Prod.snd arcs.val
  have hv : ∀ p, adj.val p = (List.finRange n).filter (fun v => decide (F.parent v = some p)) := by
    intro p
    dsimp only [adj]
    rw [buildDirectedAdjacency_val]
    dsimp only [arcs]
    rw [collectParentArcs_val,parentChildrenList_val]
  have hs : (∑ p : Fin n, (adj.val p).length) ≤ n := by
    dsimp only [adj]
    simp_rw [buildDirectedAdjacency_val]
    rw [directedAdjacency_sum_length]
    have hlen := List.length_filterMap_le (fun v => (F.parent v).map fun q => (q,v)) (List.finRange n)
    rw [collectParentArcs_val]
    simpa only [List.length_finRange] using hlen
  exact { val := {
            children := adj.val
            children_mem := by intro p v; rw [hv p]; simp
            children_nodup := fun p => by rw [hv p]; exact (List.nodup_finRange n).filter _
            children_size := hs }
          trace := arcs.trace ++ adj.trace }

theorem buildStaticTreeInput_cost {n : ℕ} (F : RootedForest n) :
    (buildStaticTreeInput F).cost ≤ 7 * n := by
  let arcs := collectParentArcs F.parent (List.finRange n)
  have ha := collectParentArcs_cost F.parent (List.finRange n)
  have hd := buildDirectedAdjacency_cost Prod.fst Prod.snd arcs.val
  have hl : arcs.val.length ≤ n := by
    dsimp only [arcs]
    rw [collectParentArcs_val]
    simpa only [List.length_finRange] using
      List.length_filterMap_le (fun v => (F.parent v).map fun q => (q,v)) (List.finRange n)
  simp only [List.length_finRange] at ha
  change (arcs.trace ++ (buildDirectedAdjacency Prod.fst Prod.snd arcs.val).trace).length ≤ _
  rw [List.length_append]
  change arcs.cost + (buildDirectedAdjacency Prod.fst Prod.snd arcs.val).cost ≤ _
  change arcs.cost ≤ _ at ha
  omega

end SSSP.External
