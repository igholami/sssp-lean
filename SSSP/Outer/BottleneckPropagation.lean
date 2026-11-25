import SSSP.Outer.DAGPropagation

/-! Traced min--max propagation on weighted DAGs. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def compWithTopMax (a b : WithTop ℝ) : Comp (WithTop ℝ) :=
  Comp.bind (KeyEntry.compWithTopLe a b) fun cmp =>
    if cmp then Comp.emit .realCopy b else Comp.emit .realCopy a

@[simp] theorem compWithTopMax_val (a b : WithTop ℝ) :
    (compWithTopMax a b).val = max a b := by
  unfold compWithTopMax
  simp only [Comp.bind_val']
  by_cases h : a ≤ b
  · rw [(KeyEntry.compWithTopLe_val a b).mpr h]
    simp only [↓reduceIte, Comp.emit_val, max_eq_right h]
  · have hh : (KeyEntry.compWithTopLe a b).val = false := by
      cases he : (KeyEntry.compWithTopLe a b).val
      · rfl
      · exact False.elim (h ((KeyEntry.compWithTopLe_val a b).mp he))
    rw [hh]
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.emit_val, max_eq_left (le_of_not_ge h)]

@[simp] theorem compWithTopMax_cost (a b : WithTop ℝ) :
    (compWithTopMax a b).cost = 3 := by
  unfold compWithTopMax
  simp only [Comp.bind_cost', KeyEntry.compWithTopLe_cost]
  split_ifs <;> rfl

noncomputable def relaxBottleneckTargets {n : ℕ} (d : WithTop ℝ) :
    List (Fin n × ℝ) → (Fin n → WithTop ℝ) → Comp (Fin n → WithTop ℝ)
  | [], labels => Comp.pure labels
  | (v,w) :: vs, labels =>
      Comp.bind (compWithTopMax d (w : WithTop ℝ)) fun candidate =>
        Comp.bind (KeyEntry.compWithTopMin (labels v) candidate) fun value =>
          Comp.bind (Comp.emit .arrayWrite (Function.update labels v value)) fun labels' =>
            relaxBottleneckTargets d vs labels'

theorem relaxBottleneckTargets_mono {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n × ℝ)) (labels : Fin n → WithTop ℝ) :
    ∀ v, (relaxBottleneckTargets d vs labels).val v ≤ labels v := by
  induction vs generalizing labels with
  | nil => intro v; exact le_refl _
  | cons p vs ih =>
    rcases p with ⟨u,w⟩
    simp only [relaxBottleneckTargets, Comp.bind_val', Comp.emit_val,
      KeyEntry.compWithTopMin_val, compWithTopMax_val]
    intro v
    have hh := ih (Function.update labels u (min (labels u) (max d (w : WithTop ℝ)))) v
    by_cases hv : v = u
    · subst v; exact hh.trans (by simp only [Function.update_self]; exact min_le_left _ _)
    · exact hh.trans (by simp only [Function.update_of_ne hv]; exact le_refl _)

theorem relaxBottleneckTargets_unchanged {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n × ℝ)) (labels : Fin n → WithTop ℝ) (v : Fin n)
    (hv : ∀ w, (v,w) ∉ vs) : (relaxBottleneckTargets d vs labels).val v = labels v := by
  induction vs generalizing labels with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨u,w⟩
    have hne : v ≠ u := by intro h; subst v; exact hv w (List.mem_cons_self ..)
    simp only [relaxBottleneckTargets, Comp.bind_val', Comp.emit_val,
      KeyEntry.compWithTopMin_val, compWithTopMax_val]
    rw [ih _ (fun w hw => hv w (List.mem_cons_of_mem _ hw)), Function.update_of_ne hne]

theorem relaxBottleneckTargets_le {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n × ℝ)) (labels : Fin n → WithTop ℝ) (v : Fin n) (w : ℝ)
    (hv : (v,w) ∈ vs) : (relaxBottleneckTargets d vs labels).val v ≤ max d (w : WithTop ℝ) := by
  induction vs generalizing labels with
  | nil => simp at hv
  | cons p vs ih =>
    rcases p with ⟨u,t⟩
    simp only [relaxBottleneckTargets, Comp.bind_val', Comp.emit_val,
      KeyEntry.compWithTopMin_val, compWithTopMax_val]
    rcases List.mem_cons.mp hv with heq | hv
    · cases heq
      exact (relaxBottleneckTargets_mono d vs _ v).trans (by
        simp only [Function.update_self]; exact min_le_right _ _)
    · exact ih _ hv

theorem relaxBottleneckTargets_cost {n : ℕ} (d : WithTop ℝ)
    (vs : List (Fin n × ℝ)) (labels : Fin n → WithTop ℝ) :
    (relaxBottleneckTargets d vs labels).cost = 7 * vs.length := by
  induction vs generalizing labels with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨u,w⟩
    simp only [relaxBottleneckTargets, Comp.bind_cost', Comp.emit_cost,
      KeyEntry.compWithTopMin_cost, compWithTopMax_cost, ih, List.length_cons]
    omega

noncomputable def sweepBottleneck (G : WeightedDigraph) :
    List (Fin G.k) → (Fin G.k → WithTop ℝ) → Comp (Fin G.k → WithTop ℝ)
  | [], labels => Comp.pure labels
  | u :: us, labels =>
      Comp.bind (Comp.emit .arrayRead (labels u)) fun d =>
        Comp.bind (relaxBottleneckTargets d (G.adj u) labels) fun labels' =>
          sweepBottleneck G us labels'

theorem sweepBottleneck_mono (G : WeightedDigraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) :
    ∀ v, (sweepBottleneck G us labels).val v ≤ labels v := by
  induction us generalizing labels with
  | nil => intro v; exact le_refl _
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    intro v
    exact (ih _ v).trans (relaxBottleneckTargets_mono (labels u) (G.adj u) labels v)

theorem sweepBottleneck_unchanged (G : WeightedDigraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) (v : Fin G.k)
    (hv : ∀ u ∈ us, ∀ w, (v,w) ∉ G.adj u) :
    (sweepBottleneck G us labels).val v = labels v := by
  induction us generalizing labels with
  | nil => rfl
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    rw [ih _ (fun z hz => hv z (List.mem_cons_of_mem _ hz)),
      relaxBottleneckTargets_unchanged _ _ _ v (hv u (List.mem_cons_self ..))]

theorem sweepBottleneck_cost (G : WeightedDigraph) (us : List (Fin G.k))
    (labels : Fin G.k → WithTop ℝ) :
    (sweepBottleneck G us labels).cost = us.length + 7 * (us.map fun u => (G.adj u).length).sum := by
  induction us generalizing labels with
  | nil => rfl
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_cost', Comp.emit_cost, relaxBottleneckTargets_cost,
      ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem sweepBottleneck_closed (G : WeightedDigraph) (rank : Fin G.k → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → rank u < rank v)
    (us : List (Fin G.k)) (hsorted : us.Pairwise fun u v => rank u < rank v)
    (labels : Fin G.k → WithTop ℝ) :
    ∀ u ∈ us, ∀ v w, (v,w) ∈ G.adj u →
      (sweepBottleneck G us labels).val v ≤ max ((sweepBottleneck G us labels).val u) (w : WithTop ℝ) := by
  induction us generalizing labels with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsorted
    let st := (relaxBottleneckTargets (labels u) (G.adj u) labels).val
    have hu : st u = labels u := relaxBottleneckTargets_unchanged _ _ _ u (by
      intro w h
      have hh := harc u u w h
      omega)
    have huf : (sweepBottleneck G us st).val u = labels u := by
      rw [sweepBottleneck_unchanged G us st u (by
        intro z hz w huw
        have h1 := hhead z hz
        have h2 := harc z u w huw
        omega), hu]
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    change ∀ z ∈ u :: us, ∀ v w, (v,w) ∈ G.adj z →
      (sweepBottleneck G us st).val v ≤ max ((sweepBottleneck G us st).val z) (w : WithTop ℝ)
    intro z hz v w hv
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [huf]
      exact (sweepBottleneck_mono G us st v).trans (relaxBottleneckTargets_le _ _ _ v w hv)
    · exact ih htail st z hz v w hv

def appendWeightedWalk {G : WeightedDigraph} :
    ∀ {s u v}, G.Walk s u → G.Walk u v → G.Walk s v
  | _, _, _, .nil _, q => q
  | _, _, _, .cons w h p, q => .cons w h (appendWeightedWalk p q)

def carryBottleneck {G : WeightedDigraph} :
    ∀ {s v}, G.Walk s v → WithTop ℝ → WithTop ℝ
  | _, _, .nil _, a => a
  | _, _, .cons w _ p, a => carryBottleneck p (max a (w : WithTop ℝ))

theorem carryBottleneck_append {G : WeightedDigraph} {s u v}
    (p : G.Walk s u) (q : G.Walk u v) (a : WithTop ℝ) :
    carryBottleneck (appendWeightedWalk p q) a = carryBottleneck q (carryBottleneck p a) := by
  induction p generalizing a with
  | nil => rfl
  | cons w h p ih => exact ih q _

theorem carryBottleneck_mono {G : WeightedDigraph} {s v} (p : G.Walk s v)
    {a b : WithTop ℝ} (hab : a ≤ b) : carryBottleneck p a ≤ carryBottleneck p b := by
  induction p generalizing a b with
  | nil => exact hab
  | cons w h p ih => exact ih (max_le_max_right (w : WithTop ℝ) hab)

def BottleneckLowerInv (G : WeightedDigraph) (seed labels : Fin G.k → WithTop ℝ) : Prop :=
  ∀ v lo, (∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s)) → lo ≤ labels v

private theorem bottleneck_candidate_lower (G : WeightedDigraph)
    (seed : Fin G.k → WithTop ℝ) (u v : Fin G.k) (w : ℝ)
    (he : (v,w) ∈ G.adj u) (d : WithTop ℝ)
    (hd : ∀ lo, (∀ s (p : G.Walk s u), lo ≤ carryBottleneck p (seed s)) → lo ≤ d)
    (lo : WithTop ℝ) (hlo : ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s)) :
    lo ≤ max d (w : WithTop ℝ) := by
  by_cases hw : lo ≤ (w : WithTop ℝ)
  · exact hw.trans (le_max_right _ _)
  · apply (hd lo ?_).trans (le_max_left _ _)
    intro s p
    have hh := hlo s (appendWeightedWalk p (.cons w he (.nil v)))
    rw [carryBottleneck_append] at hh
    change lo ≤ max (carryBottleneck p (seed s)) (w : WithTop ℝ) at hh
    exact (le_max_iff.mp hh).resolve_right hw

theorem relaxBottleneckTargets_lower (G : WeightedDigraph)
    (seed labels : Fin G.k → WithTop ℝ) (hf : BottleneckLowerInv G seed labels)
    (u : Fin G.k) (d : WithTop ℝ)
    (hd : ∀ lo, (∀ s (p : G.Walk s u), lo ≤ carryBottleneck p (seed s)) → lo ≤ d)
    (vs : List (Fin G.k × ℝ)) (hvs : ∀ p ∈ vs, p ∈ G.adj u) :
    BottleneckLowerInv G seed (relaxBottleneckTargets d vs labels).val := by
  induction vs generalizing labels with
  | nil => exact hf
  | cons p vs ih =>
    rcases p with ⟨v,w⟩
    simp only [relaxBottleneckTargets, Comp.bind_val', Comp.emit_val,
      KeyEntry.compWithTopMin_val, compWithTopMax_val]
    apply ih
    · intro z lo hlo
      by_cases hz : z = v
      · subst z
        simp only [Function.update_self]
        exact le_min (hf v lo hlo) (bottleneck_candidate_lower G seed u v w
          (hvs _ (List.mem_cons_self ..)) d hd lo hlo)
      · rw [Function.update_of_ne hz]
        exact hf z lo hlo
    · intro p hp
      exact hvs p (List.mem_cons_of_mem _ hp)

theorem sweepBottleneck_lower (G : WeightedDigraph) (seed : Fin G.k → WithTop ℝ)
    (us : List (Fin G.k)) (labels : Fin G.k → WithTop ℝ)
    (hf : BottleneckLowerInv G seed labels) :
    BottleneckLowerInv G seed (sweepBottleneck G us labels).val := by
  induction us generalizing labels with
  | nil => exact hf
  | cons u us ih =>
    simp only [sweepBottleneck, Comp.bind_val', Comp.emit_val]
    apply ih
    exact relaxBottleneckTargets_lower G seed labels hf u (labels u) (hf u) _ (fun _ h => h)

private theorem bottleneck_label_le_of_walk (G : WeightedDigraph)
    (labels : Fin G.k → WithTop ℝ)
    (hc : ∀ u v w, (v,w) ∈ G.adj u → labels v ≤ max (labels u) (w : WithTop ℝ)) :
    ∀ {s v} (p : G.Walk s v), labels v ≤ carryBottleneck p (labels s)
  | _, _, .nil _ => le_refl _
  | _, _, .cons w h p =>
      (bottleneck_label_le_of_walk G labels hc p).trans (carryBottleneck_mono p (hc _ _ w h))

/-- Exact minimum bottleneck value over all seeded directed paths. -/
theorem sweepBottleneck_correct (G : WeightedDigraph) (rank : Fin G.k → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → rank u < rank v)
    (us : List (Fin G.k)) (hsorted : us.Pairwise fun u v => rank u < rank v)
    (hcover : ∀ u, u ∈ us) (seed : Fin G.k → WithTop ℝ) :
    ∀ v lo, lo ≤ (sweepBottleneck G us seed).val v ↔
      ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s) := by
  have hf : BottleneckLowerInv G seed seed := fun v lo hlo => hlo v (.nil v)
  have hl := sweepBottleneck_lower G seed us seed hf
  have hc := sweepBottleneck_closed G rank harc us hsorted seed
  intro v lo
  constructor
  · intro hlo s p
    have hp := bottleneck_label_le_of_walk G (sweepBottleneck G us seed).val
      (fun u v w hv => hc u (hcover u) v w hv) p
    exact hlo.trans (hp.trans (carryBottleneck_mono p (sweepBottleneck_mono G us seed s)))
  · exact hl v lo

abbrev weightedUnderlying (G : WeightedDigraph) : Digraph where
  k := G.k
  l := G.l
  adj := fun u => (G.adj u).map Prod.fst
  adj_sum_len := by simpa only [List.length_map] using G.adj_sum_len

noncomputable def propagateDAGBottleneck (G : WeightedDigraph)
    (hdag : (weightedUnderlying G).IsDAG) (seed : Fin G.k → WithTop ℝ) :
    Comp (Fin G.k → WithTop ℝ) :=
  Comp.bind (topoSortDAG (weightedUnderlying G) hdag) fun order => sweepBottleneck G order seed

theorem propagateDAGBottleneck_correct (G : WeightedDigraph)
    (hdag : (weightedUnderlying G).IsDAG) (seed : Fin G.k → WithTop ℝ) :
    ∀ v lo, lo ≤ (propagateDAGBottleneck G hdag seed).val v ↔
      ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s) := by
  classical
  let order := (topoSortDAG (weightedUnderlying G) hdag).val
  obtain ⟨hperm, htop⟩ := topoSortDAG_correct (weightedUnderlying G) hdag
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange G.k)
  have hsort : order.Pairwise fun u v => order.idxOf u < order.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ u, u ∈ order := fun u => hperm.mem_iff.mpr (List.mem_finRange u)
  have harc : ∀ u v w, (v,w) ∈ G.adj u → order.idxOf u < order.idxOf v := by
    intro u v w hv
    exact htop u v (List.mem_map.mpr ⟨(v,w),hv,rfl⟩)
  exact sweepBottleneck_correct G (fun u => order.idxOf u) harc order hsort hcover seed

theorem propagateDAGBottleneck_cost (G : WeightedDigraph)
    (hdag : (weightedUnderlying G).IsDAG) (seed : Fin G.k → WithTop ℝ) :
    (propagateDAGBottleneck G hdag seed).cost ≤ 7 * G.k + 15 * G.l + 1 := by
  classical
  let order := (topoSortDAG (weightedUnderlying G) hdag).val
  have hperm := (topoSortDAG_correct (weightedUnderlying G) hdag).1
  have hlen : order.length = G.k := by simpa only [List.length_finRange, weightedUnderlying] using hperm.length_eq
  have hsum : (order.map fun u => (G.adj u).length).sum = ∑ u : Fin G.k, (G.adj u).length := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    exact (hperm.map (fun u => (G.adj u).length)).sum_eq
  have hs := G.adj_sum_len
  have ht := topoSortDAG_cost_le (weightedUnderlying G) hdag
  change (topoSortDAG (weightedUnderlying G) hdag).cost ≤ 6 * G.k + 8 * G.l + 1 at ht
  unfold propagateDAGBottleneck
  simp only [Comp.bind_cost']
  change (topoSortDAG (weightedUnderlying G) hdag).cost + (sweepBottleneck G order seed).cost ≤ _
  rw [sweepBottleneck_cost, hlen, hsum]
  omega

theorem propagateDAGBottleneck_closed (G : WeightedDigraph)
    (hdag : (weightedUnderlying G).IsDAG) (seed : Fin G.k → WithTop ℝ) :
    ∀ u v w, (v,w) ∈ G.adj u →
      (propagateDAGBottleneck G hdag seed).val v ≤
        max ((propagateDAGBottleneck G hdag seed).val u) (w : WithTop ℝ) := by
  classical
  let order := (topoSortDAG (weightedUnderlying G) hdag).val
  obtain ⟨hperm, htop⟩ := topoSortDAG_correct (weightedUnderlying G) hdag
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange G.k)
  have hsort : order.Pairwise fun u v => order.idxOf u < order.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ u, u ∈ order := fun u => hperm.mem_iff.mpr (List.mem_finRange u)
  have harc : ∀ u v w, (v,w) ∈ G.adj u → order.idxOf u < order.idxOf v := by
    intro u v w hv
    exact htop u v (List.mem_map.mpr ⟨(v,w),hv,rfl⟩)
  intro u v w hv
  exact sweepBottleneck_closed G (fun u => order.idxOf u) harc order hsort seed u (hcover u) v w hv

theorem weightedUnderlying_isDAG_of_rank (G : WeightedDigraph) (rank : Fin G.k → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → rank u < rank v) : (weightedUnderlying G).IsDAG := by
  have hedge : ∀ u v, v ∈ (weightedUnderlying G).adj u → rank u < rank v := by
    intro u v hv
    obtain ⟨⟨z,w⟩,hz,hzv⟩ := List.mem_map.mp hv
    cases hzv
    exact harc u z w hz
  have hwalk : ∀ {u v} (p : (weightedUnderlying G).Walk u v), rank u ≤ rank v := by
    intro u v p
    induction p with
    | nil => exact le_refl _
    | cons h p ih => exact (hedge _ _ h).le.trans ih
  intro u p
  cases p with
  | nil => rfl
  | cons h p => exact False.elim ((lt_irrefl _) ((hedge _ _ h).trans_le (hwalk p)))

end SSSP.Outer
