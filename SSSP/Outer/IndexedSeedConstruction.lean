import SSSP.Outer.SeedReduction

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives

noncomputable def buildIndexedOffers {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) : List (Fin n) → Comp (List (Fin k × WithTop ℝ))
  | [] => Comp.pure []
  | x :: xs =>
      Comp.bind (Comp.emit .arrayRead (block x)) fun bx =>
      Comp.bind (Comp.emit .arrayRead (values x)) fun d =>
      Comp.bind (Comp.emit .arrayWrite (bx, d)) fun item =>
      Comp.bind (buildIndexedOffers block values xs) fun rest =>
        Comp.pure (item :: rest)

theorem buildIndexedOffers_val {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) (xs : List (Fin n)) :
    (buildIndexedOffers block values xs).val = xs.map (fun x => (block x, values x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [buildIndexedOffers, Comp.bind_val', Comp.emit_val, ih]

theorem buildIndexedOffers_cost {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) (xs : List (Fin n)) :
    (buildIndexedOffers block values xs).cost = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [buildIndexedOffers, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      Comp.pure_cost, ih, List.length_cons]
    omega

noncomputable def buildIndexedSeeds {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) : Comp (Fin k → WithTop ℝ) :=
  Comp.bind (buildIndexedOffers block values (List.finRange n)) fun offers =>
    reduceTopSeedOffers k offers

theorem buildIndexedSeeds_cost {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) :
    (buildIndexedSeeds block values).cost ≤ k + 13 * n+1 := by
  unfold buildIndexedSeeds
  simp only [Comp.bind_cost', buildIndexedOffers_val, buildIndexedOffers_cost,
    List.length_finRange]
  have hr := (reduceTopSeedOffers_spec k
    ((List.finRange n).map fun x => (block x, values x))).2.2
  simp only [List.length_map, List.length_finRange] at hr
  omega

theorem buildIndexedSeeds_correct {n k : ℕ} (block : Fin n → Fin k)
    (values : Fin n → WithTop ℝ) (B : Fin k) (lo : WithTop ℝ) :
    lo ≤ (buildIndexedSeeds block values).val B ↔
      ∀ x, block x = B → lo ≤ values x := by
  unfold buildIndexedSeeds
  simp only [Comp.bind_val', buildIndexedOffers_val]
  have hs := reduceTopSeedOffers_spec k
    ((List.finRange n).map fun x => (block x, values x))
  constructor
  · intro h x hx
    apply h.trans (hs.1 B (values x) _)
    exact List.mem_map.mpr ⟨x, List.mem_finRange x, by rw [hx]⟩
  · intro h
    apply hs.2.1 B lo
    intro d hd
    obtain ⟨x, _, he⟩ := List.mem_map.mp hd
    have hh := Prod.mk.inj he
    rw [← hh.2]
    exact h x hh.1

theorem buildIndexedSeeds_id_val {n : ℕ} (values : Fin n → WithTop ℝ) :
    (buildIndexedSeeds (fun x => x) values).val = values := by
  funext x
  apply le_antisymm
  · exact (buildIndexedSeeds_correct (fun x => x) values x _).mp (le_refl _) x rfl
  · apply (buildIndexedSeeds_correct (fun x => x) values x _).mpr
    intro y hy
    subst y
    exact le_refl _

end SSSP.Outer
