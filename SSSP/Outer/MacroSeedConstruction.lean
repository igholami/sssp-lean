import SSSP.Outer.SeedReduction

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives

/-- The two endpoint offers of each isMacroFn edge. -/
noncomputable def macroEndpointOffers {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ) :
    List (Fin m) → List (Fin k × ℝ)
  | [] => []
  | e :: es => (if isMacroFn e then [(block (u e), w e), (block (v e), w e)] else []) ++
      macroEndpointOffers isMacroFn u v block w es

/-- Scan actual edge and block arrays, then emit their endpoint seed offers. -/
noncomputable def buildMacroEndpointOffers {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ) :
    List (Fin m) → Comp (List (Fin k × ℝ))
  | [] => Comp.pure []
  | e :: es =>
      Comp.bind (Comp.emit .arrayRead (isMacroFn e)) fun ism =>
        if ism then
          Comp.bind (Comp.emit .arrayRead (u e)) fun x =>
          Comp.bind (Comp.emit .arrayRead (v e)) fun y =>
          Comp.bind (Comp.emit .arrayRead (w e)) fun d =>
          Comp.bind (Comp.emit .arrayRead (block x)) fun bx =>
          Comp.bind (Comp.emit .arrayRead (block y)) fun by0 =>
          Comp.bind (Comp.emitN .arrayWrite 2 [(bx, d), (by0, d)]) fun head =>
          Comp.bind (buildMacroEndpointOffers isMacroFn u v block w es) fun tail =>
            Comp.pure (head ++ tail)
        else buildMacroEndpointOffers isMacroFn u v block w es

theorem buildMacroEndpointOffers_val {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (es : List (Fin m)) :
    (buildMacroEndpointOffers isMacroFn u v block w es).val = macroEndpointOffers isMacroFn u v block w es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [buildMacroEndpointOffers, macroEndpointOffers, Comp.bind_val', Comp.emit_val]
    cases isMacroFn e <;> simp [Comp.bind_val', Comp.emit_val, Comp.emitN_val, ih]

theorem buildMacroEndpointOffers_cost {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (es : List (Fin m)) :
    (buildMacroEndpointOffers isMacroFn u v block w es).cost ≤ 8 * es.length := by
  induction es with
  | nil => simp [buildMacroEndpointOffers]
  | cons e es ih =>
    simp only [buildMacroEndpointOffers, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    cases isMacroFn e <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      Comp.emitN_cost, Comp.emitN_val, Comp.pure_cost, List.length_cons] <;> omega

theorem macroEndpointOffers_length {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (es : List (Fin m)) : (macroEndpointOffers isMacroFn u v block w es).length ≤ 2 * es.length := by
  induction es with
  | nil => simp [macroEndpointOffers]
  | cons e es ih =>
    simp only [macroEndpointOffers, List.length_append, List.length_cons]
    cases isMacroFn e <;> simp <;> omega

theorem mem_macroEndpointOffers {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (es : List (Fin m)) (B : Fin k) (d : ℝ) :
    (B, d) ∈ macroEndpointOffers isMacroFn u v block w es ↔
      ∃ e ∈ es, isMacroFn e = true ∧ w e = d ∧ (block (u e) = B ∨ block (v e) = B) := by
  induction es with
  | nil => simp [macroEndpointOffers]
  | cons e es ih =>
    rw [macroEndpointOffers]
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hhead | htail
      · by_cases he : isMacroFn e = true
        · simp only [he, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hhead
          rcases hhead with ⟨hbu, hwd⟩ | ⟨hbv, hwd⟩
          · exact ⟨e, List.mem_cons_self .., he, hwd.symm, Or.inl hbu.symm⟩
          · exact ⟨e, List.mem_cons_self .., he, hwd.symm, Or.inr hbv.symm⟩
        · simp [he] at hhead
      · obtain ⟨f, hf, hm, hw, hb⟩ := ih.mp htail
        exact ⟨f, List.mem_cons_of_mem _ hf, hm, hw, hb⟩
    · rintro ⟨f, hf, hm, hw, hb⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · apply List.mem_append.mpr
        left
        rcases hb with hb | hb <;> simp [hm, hw, hb]
      · exact List.mem_append.mpr (Or.inr (ih.mpr ⟨f, hf, hm, hw, hb⟩))

noncomputable def buildMacroSeeds {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ) :
    Comp (Fin k → WithTop ℝ) :=
  Comp.bind (buildMacroEndpointOffers isMacroFn u v block w (List.finRange m)) fun offers =>
    reduceSeedOffers k offers

theorem buildMacroSeeds_cost {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ) :
    (buildMacroSeeds isMacroFn u v block w).cost ≤ k + 28 * m+1 := by
  unfold buildMacroSeeds
  simp only [Comp.bind_cost']
  rw [buildMacroEndpointOffers_val]
  have ha := buildMacroEndpointOffers_cost isMacroFn u v block w (List.finRange m)
  have hr := (reduceSeedOffers_spec k (buildMacroEndpointOffers isMacroFn u v block w (List.finRange m)).val).2.2
  have hl := macroEndpointOffers_length isMacroFn u v block w (List.finRange m)
  rw [buildMacroEndpointOffers_val] at hr
  rw [List.length_finRange] at ha hl
  omega

theorem buildMacroSeeds_correct {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (B : Fin k) (lo : WithTop ℝ) :
    lo ≤ (buildMacroSeeds isMacroFn u v block w).val B ↔
      ∀ e, isMacroFn e = true → (block (u e) = B ∨ block (v e) = B) → lo ≤ (w e : WithTop ℝ) := by
  unfold buildMacroSeeds
  simp only [Comp.bind_val', buildMacroEndpointOffers_val]
  have hs := reduceSeedOffers_spec k (macroEndpointOffers isMacroFn u v block w (List.finRange m))
  constructor
  · intro hlo e he hb
    exact hlo.trans (hs.1 B (w e) ((mem_macroEndpointOffers _ _ _ _ _ _ _ _).mpr
      ⟨e, List.mem_finRange e, he, rfl, hb⟩))
  · intro h
    apply hs.2.1 B lo
    intro d hd
    obtain ⟨e, _, he, hwd, hb⟩ := (mem_macroEndpointOffers _ _ _ _ _ _ _ _).mp hd
    rw [← hwd]
    exact h e he hb

theorem buildMacroSeeds_attained {m n k : ℕ} (isMacroFn : Fin m → Bool)
    (u v : Fin m → Fin n) (block : Fin n → Fin k) (w : Fin m → ℝ)
    (B : Fin k) (d : ℝ) (hd : (buildMacroSeeds isMacroFn u v block w).val B = (d : WithTop ℝ)) :
    ∃ e, isMacroFn e = true ∧ w e = d ∧ (block (u e) = B ∨ block (v e) = B) := by
  unfold buildMacroSeeds at hd
  simp only [Comp.bind_val', buildMacroEndpointOffers_val] at hd
  have hm := reduceSeedOffers_attained (macroEndpointOffers isMacroFn u v block w (List.finRange m)) B d hd
  obtain ⟨e,_,he,hw,hB⟩ := (mem_macroEndpointOffers isMacroFn u v block w _ B d).mp hm
  exact ⟨e,he,hw,hB⟩


end SSSP.Outer
