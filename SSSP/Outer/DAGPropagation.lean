import SSSP.Primitives.SearchSelect
import SSSP.Primitives.SplitFindmin

/-! Traced minimum propagation on a directed acyclic graph. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def relaxMinTargets {n : ℕ} (d : WithTop ℝ) :
    List (Fin n) → (Fin n → WithTop ℝ) → Comp (Fin n → WithTop ℝ)
  | [], labels => Comp.pure labels
  | v :: vs, labels =>
      Comp.bind (KeyEntry.compWithTopMin (labels v) d) fun value =>
        Comp.bind (Comp.emit .arrayWrite (Function.update labels v value)) fun labels' =>
          relaxMinTargets d vs labels'

theorem relaxMinTargets_mono {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n)) (labels : Fin n → WithTop ℝ) :
    ∀ v, (relaxMinTargets d vs labels).val v ≤ labels v := by
  induction vs generalizing labels with
  | nil => intro v; exact le_refl _
  | cons u vs ih =>
    simp only [relaxMinTargets, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
    intro v
    have hh := ih (Function.update labels u (min (labels u) d)) v
    by_cases hv : v = u
    · subst v; exact hh.trans (by simpa only [Function.update_self] using min_le_left (labels u) d)
    · exact hh.trans (by simp only [Function.update_of_ne hv]; exact le_refl _)

theorem relaxMinTargets_unchanged {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n)) (labels : Fin n → WithTop ℝ) (v : Fin n) (hv : v ∉ vs) :
    (relaxMinTargets d vs labels).val v = labels v := by
  induction vs generalizing labels with
  | nil => rfl
  | cons u vs ih =>
    simp only [List.mem_cons, not_or] at hv
    simp only [relaxMinTargets, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
    rw [ih _ hv.2, Function.update_of_ne hv.1]

theorem relaxMinTargets_le {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n)) (labels : Fin n → WithTop ℝ) (v : Fin n) (hv : v ∈ vs) :
    (relaxMinTargets d vs labels).val v ≤ d := by
  induction vs generalizing labels with
  | nil => simp at hv
  | cons u vs ih =>
    simp only [relaxMinTargets, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (relaxMinTargets_mono d vs _ v).trans (by simp only [Function.update_self]; exact min_le_right _ _)
    · exact ih _ hv

theorem relaxMinTargets_cost {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n)) (labels : Fin n → WithTop ℝ) :
    (relaxMinTargets d vs labels).cost = 4 * vs.length := by
  induction vs generalizing labels with
  | nil => rfl
  | cons u vs ih =>
    simp only [relaxMinTargets, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost,
      ih, List.length_cons]
    omega

noncomputable def sweepMin (G : Digraph) :
    List (Fin G.k) → (Fin G.k → WithTop ℝ) → Comp (Fin G.k → WithTop ℝ)
  | [], labels => Comp.pure labels
  | u :: us, labels =>
      Comp.bind (Comp.emit .arrayRead (labels u)) fun d =>
        Comp.bind (relaxMinTargets d (G.adj u) labels) fun labels' =>
          sweepMin G us labels'

theorem sweepMin_mono (G : Digraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) :
    ∀ v, (sweepMin G us labels).val v ≤ labels v := by
  induction us generalizing labels with
  | nil => intro v; exact le_refl _
  | cons u us ih =>
    simp only [sweepMin, Comp.bind_val', Comp.emit_val]
    intro v
    exact (ih _ v).trans (relaxMinTargets_mono (labels u) (G.adj u) labels v)

theorem sweepMin_unchanged (G : Digraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) (v : Fin G.k)
    (hv : ∀ u ∈ us, v ∉ G.adj u) : (sweepMin G us labels).val v = labels v := by
  induction us generalizing labels with
  | nil => rfl
  | cons u us ih =>
    simp only [sweepMin, Comp.bind_val', Comp.emit_val]
    rw [ih _ (fun w hw => hv w (List.mem_cons_of_mem _ hw)),
      relaxMinTargets_unchanged _ _ _ v (hv u (List.mem_cons_self ..))]

theorem sweepMin_cost (G : Digraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) :
    (sweepMin G us labels).cost = us.length + 4 * (us.map fun u => (G.adj u).length).sum := by
  induction us generalizing labels with
  | nil => rfl
  | cons u us ih =>
    simp only [sweepMin, Comp.bind_cost', Comp.emit_cost, relaxMinTargets_cost, ih,
      List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- After a topological sweep, every processed source has propagated to all its successors. -/
theorem sweepMin_closed (G : Digraph) (rank : Fin G.k → ℕ)
    (harc : ∀ u v, v ∈ G.adj u → rank u < rank v)
    (us : List (Fin G.k)) (hsorted : us.Pairwise fun u v => rank u < rank v)
    (labels : Fin G.k → WithTop ℝ) :
    ∀ u ∈ us, ∀ v ∈ G.adj u, (sweepMin G us labels).val v ≤ (sweepMin G us labels).val u := by
  induction us generalizing labels with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    let st := (relaxMinTargets (labels u) (G.adj u) labels).val
    have hu : st u = labels u := relaxMinTargets_unchanged _ _ _ u (by
      intro h
      have hh := harc u u h
      omega)
    have huf : (sweepMin G us st).val u = labels u := by
      rw [sweepMin_unchanged G us st u (by
        intro w hw huw
        have h1 := hhead w hw
        have h2 := harc w u huw
        omega), hu]
    simp only [sweepMin, Comp.bind_val', Comp.emit_val]
    change ∀ w ∈ u :: us, ∀ v ∈ G.adj w,
      (sweepMin G us st).val v ≤ (sweepMin G us st).val w
    intro w hw v hv
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [huf]
      exact (sweepMin_mono G us st v).trans (relaxMinTargets_le _ _ _ v hv)
    · exact ih htail st w hw v hv

/-- A label dominates every lower bound on the seeds that can reach it. -/
def ReachLowerInv (G : Digraph) (seed labels : Fin G.k → WithTop ℝ) : Prop :=
  ∀ v lo, (∀ s, G.Reachable s v → lo ≤ seed s) → lo ≤ labels v

theorem relaxMinTargets_lower (G : Digraph) (seed labels : Fin G.k → WithTop ℝ)
    (hf : ReachLowerInv G seed labels) (d : WithTop ℝ) (vs : List (Fin G.k))
    (hd : ∀ v ∈ vs, ∀ lo, (∀ s, G.Reachable s v → lo ≤ seed s) → lo ≤ d) :
    ReachLowerInv G seed (relaxMinTargets d vs labels).val := by
  induction vs generalizing labels with
  | nil => exact hf
  | cons u vs ih =>
    simp only [relaxMinTargets, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
    apply ih
    · intro v lo hlo
      by_cases hv : v = u
      · subst v
        simp only [Function.update_self]
        exact le_min (hf u lo hlo) (hd u (List.mem_cons_self ..) lo hlo)
      · rw [Function.update_of_ne hv]
        exact hf v lo hlo
    · intro v hv lo hlo
      exact hd v (List.mem_cons_of_mem _ hv) lo hlo

theorem sweepMin_lower (G : Digraph) (seed : Fin G.k → WithTop ℝ)
    (us : List (Fin G.k)) (labels : Fin G.k → WithTop ℝ)
    (hf : ReachLowerInv G seed labels) : ReachLowerInv G seed (sweepMin G us labels).val := by
  induction us generalizing labels with
  | nil => exact hf
  | cons u us ih =>
    simp only [sweepMin, Comp.bind_val', Comp.emit_val]
    apply ih
    apply relaxMinTargets_lower G seed labels hf
    intro v hv lo hlo
    exact hf u lo (fun s hs => hlo s (G.reachable_step hs hv))

private theorem label_le_of_walk (G : Digraph) (labels : Fin G.k → WithTop ℝ)
    (hc : ∀ u v, v ∈ G.adj u → labels v ≤ labels u) :
    ∀ {s v}, G.Walk s v → labels v ≤ labels s
  | _, _, .nil _ => le_refl _
  | _, _, .cons h rest => (label_le_of_walk G labels hc rest).trans (hc _ _ h)

/-- Exact semantic minimum over every seed with a directed path to the vertex. -/
theorem sweepMin_correct (G : Digraph) (rank : Fin G.k → ℕ)
    (harc : ∀ u v, v ∈ G.adj u → rank u < rank v)
    (us : List (Fin G.k)) (hsorted : us.Pairwise fun u v => rank u < rank v)
    (hcover : ∀ u, u ∈ us) (seed : Fin G.k → WithTop ℝ) :
    ∀ v lo, lo ≤ (sweepMin G us seed).val v ↔
      ∀ s, G.Reachable s v → lo ≤ seed s := by
  have hf : ReachLowerInv G seed seed := fun v lo hlo => hlo v (G.reachable_refl v)
  have hl := sweepMin_lower G seed us seed hf
  have hc := sweepMin_closed G rank harc us hsorted seed
  intro v lo
  constructor
  · intro hlo s hs
    obtain ⟨p⟩ := hs
    have hp := label_le_of_walk G (sweepMin G us seed).val (fun u v hv => hc u (hcover u) v hv) p
    exact hlo.trans (hp.trans (sweepMin_mono G us seed s))
  · exact hl v lo

noncomputable def propagateDAGMin (G : Digraph) (hdag : G.IsDAG)
    (seed : Fin G.k → WithTop ℝ) : Comp (Fin G.k → WithTop ℝ) :=
  Comp.bind (topoSortDAG G hdag) fun order => sweepMin G order seed

theorem propagateDAGMin_correct (G : Digraph) (hdag : G.IsDAG)
    (seed : Fin G.k → WithTop ℝ) :
    ∀ v lo, lo ≤ (propagateDAGMin G hdag seed).val v ↔
      ∀ s, G.Reachable s v → lo ≤ seed s := by
  classical
  let order := (topoSortDAG G hdag).val
  obtain ⟨hperm, harc⟩ := topoSortDAG_correct G hdag
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange G.k)
  have hsort : order.Pairwise fun u v => order.idxOf u < order.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ u, u ∈ order := fun u => hperm.mem_iff.mpr (List.mem_finRange u)
  exact sweepMin_correct G (fun u => order.idxOf u) harc order hsort hcover seed

theorem propagateDAGMin_cost (G : Digraph) (hdag : G.IsDAG)
    (seed : Fin G.k → WithTop ℝ) :
    (propagateDAGMin G hdag seed).cost ≤ 7 * G.k + 12 * G.l + 1 := by
  classical
  let order := (topoSortDAG G hdag).val
  have hperm := (topoSortDAG_correct G hdag).1
  have hlen : order.length = G.k := by simpa only [List.length_finRange] using hperm.length_eq
  have hsum : (order.map fun u => (G.adj u).length).sum = ∑ u : Fin G.k, (G.adj u).length := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    exact (hperm.map (fun u => (G.adj u).length)).sum_eq
  have hs := G.adj_sum_len
  have ht := topoSortDAG_cost_le G hdag
  unfold propagateDAGMin
  simp only [Comp.bind_cost', sweepMin_cost]
  change (topoSortDAG G hdag).cost + (order.length + 4 * (order.map fun u => (G.adj u).length).sum) ≤ _
  rw [hlen, hsum]
  omega

end SSSP.Outer
