import SSSP.Model.Graph

/-! The existing pruned-Dijkstra walk-crossing argument, extracted as a
parametric erased analysis lemma for the actual retained label columns. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model

theorem dijkstra_walk_crossing (Q : Multigraph) (R : WithTop ℝ)
    (tent : Fin Q.n→WithTop ℝ) (settled : Fin Q.n→Bool) :
    ∀ {a z : Fin Q.n} (p : Q.Walk a z),
      (∀ u ∈ p.support, settled u = true →
        ∀ e ∈ Q.adj u, tent u + (Q.w e : WithTop ℝ) ≤ R →
          tent (Q.otherEnd u e) ≤ tent u + (Q.w e : WithTop ℝ)) →
      tent a + (p.len : WithTop ℝ) ≤ R →
      settled z = false →
      ∃ w : Fin Q.n, settled w = false ∧
        tent w ≤ tent a + (p.len : WithTop ℝ) := by
  intro a z p
  induction p with
  | nil u =>
    intro _ _ huF
    refine ⟨u, huF, ?_⟩
    simp [Multigraph.Walk.len]
  | @cons a b z e hstep rest ih =>
    intro hrel hR hzF
    by_cases ha : settled a = false
    · refine ⟨a, ha, ?_⟩
      have hlen_nn : (0 : WithTop ℝ) ≤ ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (Multigraph.Walk.len_nonneg _)
      exact le_add_of_nonneg_right hlen_nn
    · have haT : settled a = true := by cases h : settled a <;> simp_all
      have he_adj : e ∈ Q.adj a := (Q.adj_mem a e).mpr (by
        rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2)
      have hoth : Q.otherEnd a e = b := by
        unfold Multigraph.otherEnd
        rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · by_cases hu : Q.u e = a
          · simp only [hu, ↓reduceIte]; rw [h2, ← hu, h1]
          · simp only [hu, ↓reduceIte]; exact h1
      have hrest_nn : (0 : WithTop ℝ) ≤ (rest.len : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr rest.len_nonneg
      have hstep_R : tent a + (Q.w e : WithTop ℝ) ≤ R := by
        have h1 : tent a + (Q.w e : WithTop ℝ) ≤
            tent a + (Q.w e : WithTop ℝ) + (rest.len : WithTop ℝ) :=
          le_add_of_nonneg_right hrest_nn
        have h2 : tent a + (Q.w e : WithTop ℝ) + (rest.len : WithTop ℝ) =
            tent a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
          rw [add_assoc, ← WithTop.coe_add]; rfl
        exact (h1.trans h2.le).trans hR
      have hb_le : tent b ≤ tent a + (Q.w e : WithTop ℝ) := by
        rw [← hoth]
        exact hrel a (by simp [Multigraph.Walk.support]) haT e he_adj hstep_R
      have hrest_R : tent b + (rest.len : WithTop ℝ) ≤ R := by
        calc tent b + (rest.len : WithTop ℝ)
            ≤ (tent a + (Q.w e : WithTop ℝ)) + (rest.len : WithTop ℝ) :=
              add_le_add hb_le (le_refl _)
          _ = tent a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
              rw [add_assoc, ← WithTop.coe_add]; rfl
          _ ≤ R := hR
      have hrel_rest : ∀ u ∈ rest.support, settled u = true →
          ∀ e' ∈ Q.adj u, tent u + (Q.w e' : WithTop ℝ) ≤ R →
            tent (Q.otherEnd u e') ≤ tent u + (Q.w e' : WithTop ℝ) :=
        fun u hu => hrel u (List.mem_cons_of_mem _ hu)
      obtain ⟨w, hwF, hw_le⟩ := ih hrel_rest hrest_R hzF
      refine ⟨w, hwF, ?_⟩
      calc tent w ≤ tent b + (rest.len : WithTop ℝ) := hw_le
        _ ≤ (tent a + (Q.w e : WithTop ℝ)) + (rest.len : WithTop ℝ) := add_le_add hb_le (le_refl _)
        _ = tent a + ((Multigraph.Walk.cons e hstep rest).len : WithTop ℝ) := by
            rw [add_assoc, ← WithTop.coe_add]; rfl


end SSSP.Routing
