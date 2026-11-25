import SSSP.Outer.BottleneckPropagation

/-! Block-topological min--max propagation with actual certified block closures. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def relaxBlockEdges {n : ℕ} (frozen : Fin n → WithTop ℝ) :
    List (Fin n × Fin n × ℝ) → (Fin n → WithTop ℝ) → Comp (Fin n → WithTop ℝ)
  | [], labels => Comp.pure labels
  | (u,v,w) :: es, labels =>
      Comp.bind (Comp.emit .arrayRead (frozen u)) fun source =>
        Comp.bind (compWithTopMax source (w : WithTop ℝ)) fun candidate =>
          Comp.bind (KeyEntry.compWithTopMin (labels v) candidate) fun value =>
            Comp.bind (Comp.emit .arrayWrite (Function.update labels v value)) fun labels' =>
              relaxBlockEdges frozen es labels'

theorem relaxBlockEdges_mono {n : ℕ} (frozen : Fin n → WithTop ℝ)
    (es : List (Fin n × Fin n × ℝ)) (labels : Fin n → WithTop ℝ) :
    ∀ v, (relaxBlockEdges frozen es labels).val v ≤ labels v := by
  induction es generalizing labels with
  | nil => intro v; exact le_refl _
  | cons e es ih =>
    rcases e with ⟨u,v,w⟩
    simp only [relaxBlockEdges, Comp.bind_val', Comp.emit_val, compWithTopMax_val,
      KeyEntry.compWithTopMin_val]
    intro z
    have hh := ih (Function.update labels v (min (labels v) (max (frozen u) (w : WithTop ℝ)))) z
    by_cases hz : z = v
    · subst z; exact hh.trans (by simp only [Function.update_self]; exact min_le_left _ _)
    · exact hh.trans (by simp only [Function.update_of_ne hz]; exact le_refl _)

theorem relaxBlockEdges_unchanged {n : ℕ} (frozen : Fin n → WithTop ℝ)
    (es : List (Fin n × Fin n × ℝ)) (labels : Fin n → WithTop ℝ) (v : Fin n)
    (hv : ∀ e ∈ es, e.2.1 ≠ v) : (relaxBlockEdges frozen es labels).val v = labels v := by
  induction es generalizing labels with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,z,w⟩
    simp only [relaxBlockEdges, Comp.bind_val', Comp.emit_val, compWithTopMax_val,
      KeyEntry.compWithTopMin_val]
    rw [ih _ (fun e he => hv e (List.mem_cons_of_mem _ he)),
      Function.update_of_ne (Ne.symm (hv _ (List.mem_cons_self ..)))]

theorem relaxBlockEdges_le {n : ℕ} (frozen : Fin n → WithTop ℝ)
    (es : List (Fin n × Fin n × ℝ)) (labels : Fin n → WithTop ℝ)
    (u v : Fin n) (w : ℝ) (he : (u,v,w) ∈ es) :
    (relaxBlockEdges frozen es labels).val v ≤ max (frozen u) (w : WithTop ℝ) := by
  induction es generalizing labels with
  | nil => simp at he
  | cons e es ih =>
    rcases e with ⟨x,y,t⟩
    simp only [relaxBlockEdges, Comp.bind_val', Comp.emit_val, compWithTopMax_val,
      KeyEntry.compWithTopMin_val]
    rcases List.mem_cons.mp he with h | h
    · cases h
      exact (relaxBlockEdges_mono frozen es _ v).trans (by
        simp only [Function.update_self]; exact min_le_right _ _)
    · exact ih _ h

theorem relaxBlockEdges_cost {n : ℕ} (frozen : Fin n → WithTop ℝ)
    (es : List (Fin n × Fin n × ℝ)) (labels : Fin n → WithTop ℝ) :
    (relaxBlockEdges frozen es labels).cost = 8 * es.length := by
  induction es generalizing labels with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,v,w⟩
    simp only [relaxBlockEdges, Comp.bind_cost', Comp.emit_cost, compWithTopMax_cost,
      KeyEntry.compWithTopMin_cost, ih, List.length_cons]
    omega

private theorem cross_candidate_lower (G : WeightedDigraph) (seed frozen : Fin G.k → WithTop ℝ)
    (hf : BottleneckLowerInv G seed frozen) (u v : Fin G.k) (w : ℝ) (he : (v,w) ∈ G.adj u)
    (lo : WithTop ℝ) (hlo : ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s)) :
    lo ≤ max (frozen u) (w : WithTop ℝ) := by
  by_cases hw : lo ≤ (w : WithTop ℝ)
  · exact hw.trans (le_max_right _ _)
  · apply (hf u lo ?_).trans (le_max_left _ _)
    intro s p
    have hh := hlo s (appendWeightedWalk p (.cons w he (.nil v)))
    rw [carryBottleneck_append] at hh
    change lo ≤ max (carryBottleneck p (seed s)) (w : WithTop ℝ) at hh
    exact (le_max_iff.mp hh).resolve_right hw

theorem relaxBlockEdges_lower (G : WeightedDigraph) (seed frozen labels : Fin G.k → WithTop ℝ)
    (hf : BottleneckLowerInv G seed frozen) (hl : BottleneckLowerInv G seed labels)
    (es : List (Fin G.k × Fin G.k × ℝ))
    (he : ∀ e ∈ es, (e.2.1,e.2.2) ∈ G.adj e.1) :
    BottleneckLowerInv G seed (relaxBlockEdges frozen es labels).val := by
  induction es generalizing labels with
  | nil => exact hl
  | cons e es ih =>
    rcases e with ⟨u,v,w⟩
    simp only [relaxBlockEdges, Comp.bind_val', Comp.emit_val, compWithTopMax_val,
      KeyEntry.compWithTopMin_val]
    apply ih
    · intro z lo hlo
      by_cases hz : z = v
      · subst z
        simp only [Function.update_self]
        exact le_min (hl v lo hlo) (cross_candidate_lower G seed frozen hf u v w
          (he _ (List.mem_cons_self ..)) lo hlo)
      · rw [Function.update_of_ne hz]
        exact hl z lo hlo
    · intro e he'
      exact he e (List.mem_cons_of_mem _ he')

theorem relaxBlockEdges_nonneg (G : WeightedDigraph) (frozen labels : Fin G.k → WithTop ℝ)
    (hl : ∀ v, 0 ≤ labels v) (es : List (Fin G.k × Fin G.k × ℝ))
    (he : ∀ e ∈ es, (e.2.1,e.2.2) ∈ G.adj e.1) :
    ∀ v, 0 ≤ (relaxBlockEdges frozen es labels).val v := by
  induction es generalizing labels with
  | nil => exact hl
  | cons e es ih =>
    rcases e with ⟨u,v,w⟩
    simp only [relaxBlockEdges, Comp.bind_val', Comp.emit_val, compWithTopMax_val,
      KeyEntry.compWithTopMin_val]
    apply ih
    · intro z
      by_cases hz : z = v
      · subst z
        simp only [Function.update_self]
        exact le_min (hl v) ((WithTop.coe_le_coe.mpr (G.w_nonneg u (v,w)
          (he _ (List.mem_cons_self ..)))).trans (le_max_right _ _))
      · rw [Function.update_of_ne hz]
        exact hl z
    · intro e he'
      exact he e (List.mem_cons_of_mem _ he')

/-- Certified actual block closure operations, instantiated by the traced tree primitive. -/
structure BlockBottleneckSystem (G : WeightedDigraph) where
  numBlocks : ℕ
  blockOf : Fin G.k → Fin numBlocks
  crossEdges : Fin numBlocks → List (Fin G.k × Fin G.k × ℝ)
  cross_mem : ∀ B u v w, (u,v,w) ∈ crossEdges B ↔
    blockOf u = B ∧ blockOf v ≠ B ∧ (v,w) ∈ G.adj u
  close : Fin numBlocks → (Fin G.k → WithTop ℝ) → Comp (Fin G.k → WithTop ℝ)
  close_mono : ∀ B labels v, (close B labels).val v ≤ labels v
  close_outside : ∀ B labels v, blockOf v ≠ B → (close B labels).val v = labels v
  close_nonneg : ∀ B labels, (∀ v, 0 ≤ labels v) → ∀ v, 0 ≤ (close B labels).val v
  close_internal : ∀ B labels, (∀ v, 0 ≤ labels v) → ∀ u v w, blockOf u = B → blockOf v = B →
    (v,w) ∈ G.adj u → (close B labels).val v ≤ max ((close B labels).val u) (w : WithTop ℝ)
  close_lower : ∀ B seed labels, (∀ v, 0 ≤ labels v) → BottleneckLowerInv G seed labels →
    BottleneckLowerInv G seed (close B labels).val
  closeBudget : Fin numBlocks → ℕ
  close_cost : ∀ B labels, (close B labels).cost ≤ closeBudget B

namespace BlockBottleneckSystem
variable {G : WeightedDigraph} (S : BlockBottleneckSystem G)

noncomputable def sweep : List (Fin S.numBlocks) → (Fin G.k → WithTop ℝ) → Comp (Fin G.k → WithTop ℝ)
  | [], labels => Comp.pure labels
  | B :: Bs, labels => Comp.bind (S.close B labels) fun closed =>
      Comp.bind (relaxBlockEdges closed (S.crossEdges B) closed) fun after =>
        sweep Bs after

theorem sweep_mono (Bs : List (Fin S.numBlocks)) (labels : Fin G.k → WithTop ℝ) :
    ∀ v, (S.sweep Bs labels).val v ≤ labels v := by
  induction Bs generalizing labels with
  | nil => intro v; exact le_refl _
  | cons B Bs ih =>
    simp only [sweep, Comp.bind_val']
    intro v
    exact (ih _ v).trans ((relaxBlockEdges_mono _ _ _ v).trans (S.close_mono B labels v))

theorem cross_valid (B : Fin S.numBlocks) (e : Fin G.k × Fin G.k × ℝ)
    (he : e ∈ S.crossEdges B) : (e.2.1,e.2.2) ∈ G.adj e.1 :=
  ((S.cross_mem B e.1 e.2.1 e.2.2).mp he).2.2

theorem sweep_nonneg (Bs : List (Fin S.numBlocks)) (labels : Fin G.k → WithTop ℝ)
    (hn : ∀ v, 0 ≤ labels v) : ∀ v, 0 ≤ (S.sweep Bs labels).val v := by
  induction Bs generalizing labels with
  | nil => exact hn
  | cons B Bs ih =>
    simp only [sweep, Comp.bind_val']
    apply ih
    exact relaxBlockEdges_nonneg G _ _ (S.close_nonneg B labels hn) _ (S.cross_valid B)

theorem sweep_lower (seed : Fin G.k → WithTop ℝ) (Bs : List (Fin S.numBlocks))
    (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v)
    (hl : BottleneckLowerInv G seed labels) :
    BottleneckLowerInv G seed (S.sweep Bs labels).val := by
  induction Bs generalizing labels with
  | nil => exact hl
  | cons B Bs ih =>
    simp only [sweep, Comp.bind_val']
    apply ih
    · exact relaxBlockEdges_nonneg G _ _ (S.close_nonneg B labels hn) _ (S.cross_valid B)
    · have hc := S.close_lower B seed labels hn hl
      exact relaxBlockEdges_lower G seed _ _ hc hc _ (S.cross_valid B)

theorem cross_rank (rank : Fin S.numBlocks → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → S.blockOf u ≠ S.blockOf v →
      rank (S.blockOf u) < rank (S.blockOf v))
    (B : Fin S.numBlocks) (e : Fin G.k × Fin G.k × ℝ) (he : e ∈ S.crossEdges B) :
    rank B < rank (S.blockOf e.2.1) := by
  obtain ⟨hu,hv,ha⟩ := (S.cross_mem B e.1 e.2.1 e.2.2).mp he
  have hne : S.blockOf e.1 ≠ S.blockOf e.2.1 := by intro h; exact hv (h.symm.trans hu)
  simpa only [hu] using harc e.1 e.2.1 e.2.2 ha hne

theorem sweep_unchanged (rank : Fin S.numBlocks → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → S.blockOf u ≠ S.blockOf v →
      rank (S.blockOf u) < rank (S.blockOf v))
    (Bs : List (Fin S.numBlocks)) (labels : Fin G.k → WithTop ℝ) (v : Fin G.k)
    (hprev : ∀ B ∈ Bs, rank (S.blockOf v) < rank B) : (S.sweep Bs labels).val v = labels v := by
  induction Bs generalizing labels with
  | nil => rfl
  | cons B Bs ih =>
    simp only [sweep, Comp.bind_val']
    rw [ih _ (fun C hC => hprev C (List.mem_cons_of_mem _ hC))]
    rw [relaxBlockEdges_unchanged _ _ _ v (by
      intro e he hdst
      have h1 := S.cross_rank rank harc B e he
      have h2 := hprev B (List.mem_cons_self ..)
      rw [hdst] at h1
      omega)]
    exact S.close_outside B labels v (by
      intro h
      have hh := hprev B (List.mem_cons_self ..)
      rw [h] at hh
      omega)

theorem cross_unchanged_inside (B : Fin S.numBlocks) (labels : Fin G.k → WithTop ℝ)
    (v : Fin G.k) (hv : S.blockOf v = B) :
    (relaxBlockEdges labels (S.crossEdges B) labels).val v = labels v := by
  apply relaxBlockEdges_unchanged
  intro e he hdst
  have hne := ((S.cross_mem B e.1 e.2.1 e.2.2).mp he).2.1
  exact hne (hdst ▸ hv)

theorem sweep_closed (rank : Fin S.numBlocks → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → S.blockOf u ≠ S.blockOf v →
      rank (S.blockOf u) < rank (S.blockOf v))
    (Bs : List (Fin S.numBlocks)) (hsorted : Bs.Pairwise fun B C => rank B < rank C)
    (labels : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ labels v) :
    ∀ B ∈ Bs, ∀ u v w, S.blockOf u = B → (v,w) ∈ G.adj u →
      (S.sweep Bs labels).val v ≤ max ((S.sweep Bs labels).val u) (w : WithTop ℝ) := by
  induction Bs generalizing labels with
  | nil => simp
  | cons B Bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    let closed := (S.close B labels).val
    let after := (relaxBlockEdges closed (S.crossEdges B) closed).val
    have hnAfter : ∀ v, 0 ≤ after v :=
      relaxBlockEdges_nonneg G _ _ (S.close_nonneg B labels hn) _ (S.cross_valid B)
    have hinside : ∀ v, S.blockOf v = B → (S.sweep Bs after).val v = closed v := by
      intro v hv
      rw [S.sweep_unchanged rank harc Bs after v (by
        intro C hC
        rw [hv]
        exact hhead C hC)]
      exact S.cross_unchanged_inside B closed v hv
    simp only [sweep, Comp.bind_val']
    change ∀ C ∈ B :: Bs, ∀ u v w, S.blockOf u = C → (v,w) ∈ G.adj u →
      (S.sweep Bs after).val v ≤ max ((S.sweep Bs after).val u) (w : WithTop ℝ)
    intro C hC u v w hu hv
    rcases List.mem_cons.mp hC with hCB | hC
    · have huB : S.blockOf u = B := hu.trans hCB
      rw [hinside u huB]
      by_cases hvB : S.blockOf v = B
      · rw [hinside v hvB]
        exact S.close_internal B labels hn u v w huB hvB hv
      · have he : (u,v,w) ∈ S.crossEdges B := (S.cross_mem B u v w).mpr ⟨huB,hvB,hv⟩
        exact (S.sweep_mono Bs after v).trans (relaxBlockEdges_le closed _ closed u v w he)
    · exact ih htail after hnAfter C hC u v w hu hv

private theorem closed_path_bound (labels : Fin G.k → WithTop ℝ)
    (hc : ∀ u v w, (v,w) ∈ G.adj u → labels v ≤ max (labels u) (w : WithTop ℝ)) :
    ∀ {u v} (p : G.Walk u v), labels v ≤ carryBottleneck p (labels u)
  | _, _, .nil _ => le_refl _
  | _, _, .cons w h p => (closed_path_bound labels hc p).trans (carryBottleneck_mono p (hc _ _ w h))

theorem sweep_correct (rank : Fin S.numBlocks → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → S.blockOf u ≠ S.blockOf v →
      rank (S.blockOf u) < rank (S.blockOf v))
    (Bs : List (Fin S.numBlocks)) (hsorted : Bs.Pairwise fun B C => rank B < rank C)
    (hcover : ∀ B, B ∈ Bs) (seed : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ seed v) :
    ∀ v lo, lo ≤ (S.sweep Bs seed).val v ↔
      ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s) := by
  have hl := S.sweep_lower seed Bs seed hn (fun v lo hlo => hlo v (.nil v))
  have hc := S.sweep_closed rank harc Bs hsorted seed hn
  intro v lo
  constructor
  · intro hlo s p
    have hp := closed_path_bound (S.sweep Bs seed).val
      (fun u v w hv => hc (S.blockOf u) (hcover _) u v w rfl hv) p
    exact hlo.trans (hp.trans (carryBottleneck_mono p (S.sweep_mono Bs seed s)))
  · exact hl v lo

theorem sweep_cost (Bs : List (Fin S.numBlocks)) (labels : Fin G.k → WithTop ℝ) :
    (S.sweep Bs labels).cost ≤ (Bs.map S.closeBudget).sum +
      8 * (Bs.map fun B => (S.crossEdges B).length).sum := by
  induction Bs generalizing labels with
  | nil => simp [sweep]
  | cons B Bs ih =>
    have hc := S.close_cost B labels
    have hi := ih (relaxBlockEdges (S.close B labels).val (S.crossEdges B) (S.close B labels).val).val
    simp only [sweep, Comp.bind_cost', relaxBlockEdges_cost, List.map_cons, List.sum_cons]
    omega

theorem sweep_cost_all (Bs : List (Fin S.numBlocks))
    (hperm : Bs.Perm (List.finRange S.numBlocks)) (labels : Fin G.k → WithTop ℝ) :
    (S.sweep Bs labels).cost ≤ (∑ B : Fin S.numBlocks, S.closeBudget B) +
      8 * ∑ B : Fin S.numBlocks, (S.crossEdges B).length := by
  classical
  have hc : (Bs.map S.closeBudget).sum = ∑ B : Fin S.numBlocks, S.closeBudget B := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    exact (hperm.map S.closeBudget).sum_eq
  have he : (Bs.map fun B => (S.crossEdges B).length).sum =
      ∑ B : Fin S.numBlocks, (S.crossEdges B).length := by
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    exact (hperm.map (fun B => (S.crossEdges B).length)).sum_eq
  simpa only [hc,he] using S.sweep_cost Bs labels

end BlockBottleneckSystem
end SSSP.Outer
