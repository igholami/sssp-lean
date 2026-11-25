import SSSP.Outer.BottleneckPropagation
import SSSP.Local.OwnerDecomposition

/-! Two actual bottleneck sweeps on supplied parent/child adjacency arrays. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

/-- Input adjacency arrays for a rooted forest, with their exact parent-edge specification. -/
structure RootedBottleneckNetwork (n : ℕ) where
  forest : RootedTree n
  weight : Fin n → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  upAdj : Fin n → List (Fin n × ℝ)
  downAdj : Fin n → List (Fin n × ℝ)
  up_mem : ∀ u v w, (v,w) ∈ upAdj u ↔ forest.parent u = some v ∧ w = weight u
  down_mem : ∀ u v w, (v,w) ∈ downAdj u ↔ forest.parent v = some u ∧ w = weight v
  up_size : (∑ u : Fin n, (upAdj u).length) ≤ n
  down_size : (∑ u : Fin n, (downAdj u).length) ≤ n

namespace RootedBottleneckNetwork
variable {n : ℕ} (N : RootedBottleneckNetwork n)

abbrev directionGraph (up : Bool) : WeightedDigraph where
  k := n
  l := n
  adj := if up then N.upAdj else N.downAdj
  w_nonneg := by
    intro u p hp
    cases up
    · exact (N.down_mem u p.1 p.2).mp hp |>.2 ▸ N.weight_nonneg p.1
    · exact (N.up_mem u p.1 p.2).mp hp |>.2 ▸ N.weight_nonneg u
  adj_sum_len := by cases up; exact N.down_size; exact N.up_size

abbrev fullGraph : WeightedDigraph where
  k := n
  l := 2 * n
  adj := fun u => N.upAdj u ++ N.downAdj u
  w_nonneg := by
    intro u p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (N.up_mem u p.1 p.2).mp hp |>.2 ▸ N.weight_nonneg u
    · exact (N.down_mem u p.1 p.2).mp hp |>.2 ▸ N.weight_nonneg p.1
  adj_sum_len := by
    simp only [List.length_append, Finset.sum_add_distrib]
    have hu := N.up_size
    have hd := N.down_size
    omega

theorem direction_sub_full (up : Bool) (u v : Fin n) (w : ℝ)
    (h : (v,w) ∈ (N.directionGraph up).adj u) : (v,w) ∈ N.fullGraph.adj u := by
  cases up
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl h)

theorem directionGraph_isDAG (up : Bool) : (weightedUnderlying (N.directionGraph up)).IsDAG := by
  cases up
  · apply weightedUnderlying_isDAG_of_rank _ N.forest.depth
    intro u v w h
    obtain ⟨hp,_⟩ := (N.down_mem u v w).mp h
    have hd := N.forest.depth_parent v u hp
    omega
  · apply weightedUnderlying_isDAG_of_rank _ (fun u => n - N.forest.depth u)
    intro u v w h
    obtain ⟨hp,_⟩ := (N.up_mem u v w).mp h
    have hd := N.forest.depth_parent u v hp
    have hu := N.forest.depth_lt u
    omega

def ParentClosed (labels : Fin n → WithTop ℝ) : Prop :=
  ∀ u p, N.forest.parent u = some p → labels p ≤ max (labels u) (N.weight u : WithTop ℝ)

theorem parentClosed_update (labels : Fin n → WithTop ℝ) (hf : N.ParentClosed labels)
    (u v : Fin n) (hp : N.forest.parent v = some u) :
    N.ParentClosed (Function.update labels v (min (labels v) (max (labels u) (N.weight v : WithTop ℝ)))) := by
  have huv : u ≠ v := by
    intro h
    subst u
    have hd := N.forest.depth_parent v v hp
    omega
  intro x p hxp
  by_cases hx : x = v
  · subst x
    have hpu : p = u := Option.some.inj (hxp.symm.trans hp)
    subst p
    rw [Function.update_of_ne huv, Function.update_self, max_min_distrib_right]
    exact le_min (hf v u hp) ((le_max_left (labels u) (N.weight v : WithTop ℝ)).trans (le_max_left _ _))
  · by_cases hpv : p = v
    · subst p
      rw [Function.update_self, Function.update_of_ne hx]
      exact (min_le_left _ _).trans (hf x v hxp)
    · rw [Function.update_of_ne hpv, Function.update_of_ne hx]
      exact hf x p hxp

theorem relaxDown_parentClosed (labels : Fin n → WithTop ℝ) (hf : N.ParentClosed labels)
    (u : Fin n) (d : WithTop ℝ) (hd : labels u = d)
    (vs : List (Fin n × ℝ)) (hvs : ∀ p ∈ vs, p ∈ N.downAdj u) :
    N.ParentClosed (relaxBottleneckTargets d vs labels).val := by
  induction vs generalizing labels with
  | nil => exact hf
  | cons p vs ih =>
    rcases p with ⟨v,w⟩
    obtain ⟨hp,hw⟩ := (N.down_mem u v w).mp (hvs _ (List.mem_cons_self ..))
    subst w
    have huv : u ≠ v := by
      intro h
      subst u
      have hh := N.forest.depth_parent v v hp
      omega
    simp only [relaxBottleneckTargets, Comp.bind_val', Comp.emit_val,
      KeyEntry.compWithTopMin_val, compWithTopMax_val]
    apply ih
    · simpa only [hd] using N.parentClosed_update labels hf u v hp
    · rw [Function.update_of_ne huv]
      exact hd
    · intro p hp
      exact hvs p (List.mem_cons_of_mem _ hp)

theorem sweepDown_parentClosed (us : List (Fin n)) (labels : Fin n → WithTop ℝ)
    (hf : N.ParentClosed labels) :
    N.ParentClosed (sweepBottleneck (N.directionGraph false) us labels).val := by
  induction us generalizing labels with
  | nil => exact hf
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    apply ih
    exact N.relaxDown_parentClosed labels hf u (labels u) rfl _ (fun _ h => h)

theorem sweepDirection_lower (up : Bool) (seed : Fin n → WithTop ℝ)
    (us : List (Fin n)) (labels : Fin n → WithTop ℝ)
    (hf : BottleneckLowerInv N.fullGraph seed labels) :
    BottleneckLowerInv N.fullGraph seed (sweepBottleneck (N.directionGraph up) us labels).val := by
  induction us generalizing labels with
  | nil => exact hf
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    apply ih
    apply relaxBottleneckTargets_lower N.fullGraph seed labels hf u (labels u) (hf u)
    intro p hp
    exact N.direction_sub_full up u p.1 p.2 hp

noncomputable def propagate (seed : Fin n → WithTop ℝ) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (propagateDAGBottleneck (N.directionGraph true) (N.directionGraph_isDAG true) seed) fun down =>
    propagateDAGBottleneck (N.directionGraph false) (N.directionGraph_isDAG false) down

private theorem closed_path_bound (labels : Fin n → WithTop ℝ)
    (hc : ∀ u v w, (v,w) ∈ N.fullGraph.adj u → labels v ≤ max (labels u) (w : WithTop ℝ)) :
    ∀ {s v} (p : N.fullGraph.Walk s v), labels v ≤ carryBottleneck p (labels s)
  | _, _, .nil _ => le_refl _
  | _, _, .cons w h p =>
      (closed_path_bound labels hc p).trans (carryBottleneck_mono p (hc _ _ w h))

/-- Two forest sweeps compute the exact seeded minimum bottleneck value. -/
theorem propagate_correct (seed : Fin n → WithTop ℝ) :
    ∀ v lo, lo ≤ (N.propagate seed).val v ↔
      ∀ s (p : N.fullGraph.Walk s v), lo ≤ carryBottleneck p (seed s) := by
  let mid := (propagateDAGBottleneck (N.directionGraph true) (N.directionGraph_isDAG true) seed).val
  let final := (propagateDAGBottleneck (N.directionGraph false) (N.directionGraph_isDAG false) mid).val
  have hmid_lower : BottleneckLowerInv N.fullGraph seed mid := by
    apply N.sweepDirection_lower true seed _ seed
    exact fun v lo hlo => hlo v (.nil v)
  have hfinal_lower : BottleneckLowerInv N.fullGraph seed final :=
    N.sweepDirection_lower false seed _ mid hmid_lower
  have hmid_parent : N.ParentClosed mid := by
    intro u p hp
    exact propagateDAGBottleneck_closed (N.directionGraph true) (N.directionGraph_isDAG true) seed
      u p (N.weight u) ((N.up_mem u p (N.weight u)).mpr ⟨hp,rfl⟩)
  have hfinal_parent : N.ParentClosed final := N.sweepDown_parentClosed _ mid hmid_parent
  have hfinal_down := propagateDAGBottleneck_closed (N.directionGraph false)
    (N.directionGraph_isDAG false) mid
  have hclosed : ∀ u v w, (v,w) ∈ N.fullGraph.adj u → final v ≤ max (final u) (w : WithTop ℝ) := by
    intro u v w h
    rcases List.mem_append.mp h with hu | hd
    · obtain ⟨hp,hw⟩ := (N.up_mem u v w).mp hu
      subst w
      exact hfinal_parent u v hp
    · exact hfinal_down u v w hd
  have hmono : ∀ v, final v ≤ seed v := by
    intro v
    exact (sweepBottleneck_mono (N.directionGraph false) _ mid v).trans
      (sweepBottleneck_mono (N.directionGraph true) _ seed v)
  intro v lo
  change lo ≤ final v ↔ _
  constructor
  · intro hlo s p
    exact hlo.trans ((N.closed_path_bound final hclosed p).trans (carryBottleneck_mono p (hmono s)))
  · exact hfinal_lower v lo

theorem propagate_cost (seed : Fin n → WithTop ℝ) :
    (N.propagate seed).cost ≤ 44 * n + 2 := by
  have hu := propagateDAGBottleneck_cost (N.directionGraph true) (N.directionGraph_isDAG true) seed
  let mid := (propagateDAGBottleneck (N.directionGraph true) (N.directionGraph_isDAG true) seed).val
  have hd := propagateDAGBottleneck_cost (N.directionGraph false) (N.directionGraph_isDAG false) mid
  change (propagateDAGBottleneck (N.directionGraph true) (N.directionGraph_isDAG true) seed).cost ≤
    7 * n + 15 * n + 1 at hu
  change (propagateDAGBottleneck (N.directionGraph false) (N.directionGraph_isDAG false) mid).cost ≤
    7 * n + 15 * n + 1 at hd
  unfold propagate
  simp only [Comp.bind_cost']
  change (propagateDAGBottleneck (N.directionGraph true) (N.directionGraph_isDAG true) seed).cost +
    (propagateDAGBottleneck (N.directionGraph false) (N.directionGraph_isDAG false) mid).cost ≤ _
  omega

end RootedBottleneckNetwork
end SSSP.Outer
