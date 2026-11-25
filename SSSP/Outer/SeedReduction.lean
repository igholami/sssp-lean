import SSSP.Primitives.SplitFindmin
import SSSP.Model.CostModel
import Mathlib.Tactic
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
noncomputable def reduceSeedOffers (n : ℕ)
    (initList : List (Fin n × ℝ)) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ : Fin n => (⊤ : WithTop ℝ))) fun arr0 =>
    Comp.foldlM
      (fun (arr : Fin n → WithTop ℝ) (item : Fin n × ℝ) =>
        Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
        Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
          Comp.emit .arrayWrite (Function.update arr item.1 m))
      arr0 initList

theorem reduceSeedOffers_spec (n : ℕ)
    (initList : List (Fin n × ℝ)) :
    let res := (reduceSeedOffers n initList).val
    (∀ (x : Fin n) (v : ℝ), (x, v) ∈ initList → res x ≤ (v : WithTop ℝ)) ∧
    (∀ (x : Fin n) (c : WithTop ℝ),
      (∀ (v : ℝ), (x, v) ∈ initList → c ≤ (v : WithTop ℝ)) → c ≤ res x) ∧
    (reduceSeedOffers n initList).cost ≤ n + 5 * initList.length := by
  let step : (Fin n → WithTop ℝ) → Fin n × ℝ → Comp (Fin n → WithTop ℝ) :=
    fun arr item =>
      Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
      Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
        Comp.emit .arrayWrite (Function.update arr item.1 m)
  have hfold : ∀ (ls : List (Fin n × ℝ)) (arr : Fin n → WithTop ℝ),
      let r := (Comp.foldlM step arr ls).val
      (∀ x, r x ≤ arr x) ∧
      (∀ x v, (x, v) ∈ ls → r x ≤ (v : WithTop ℝ)) ∧
      (∀ x c, c ≤ arr x → (∀ v, (x, v) ∈ ls → c ≤ (v : WithTop ℝ)) → c ≤ r x) ∧
      (Comp.foldlM step arr ls).cost = 5 * ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      exact ⟨fun _ => le_refl _, (fun _ _ h => by cases h), fun _ _ h _ => h, by simp [Comp.foldlM]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr hd.1 (min (arr hd.1) (hd.2 : WithTop ℝ)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      have hsc : (step arr hd).cost = 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost]
      have hrec := ih (step arr hd).val
      simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', List.length_cons]
      refine ⟨?_, ?_, ?_, by omega⟩
      · intro x
        refine (hrec.1 x).trans ?_
        rw [hsv]
        by_cases hx : x = hd.1
        · subst hx; rw [Function.update_self]; exact min_le_left _ _
        · rw [Function.update_of_ne hx]
      · intro x v hmem
        rcases List.mem_cons.mp hmem with h | htl
        · cases h
          refine (hrec.1 x).trans ?_
          rw [hsv, Function.update_self]; exact min_le_right _ _
        · exact hrec.2.1 x v htl
      · intro x c hca hcls
        apply hrec.2.2.1 x c
        · rw [hsv]
          by_cases hx : x = hd.1
          · subst hx; rw [Function.update_self]
            exact le_min hca (hcls hd.2 (List.mem_cons_self ..))
          · rw [Function.update_of_ne hx]; exact hca
        · intro v hv; exact hcls v (List.mem_cons_of_mem _ hv)
  have hf := hfold initList (fun _ => ⊤)
  unfold reduceSeedOffers
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hf.2.1, fun x c hc => hf.2.2.1 x c le_top hc, ?_⟩
  change n + (Comp.foldlM step (fun _ => ⊤) initList).cost ≤ _
  omega


noncomputable def reduceTopSeedOffers (n : ℕ)
    (initList : List (Fin n × WithTop ℝ)) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ : Fin n => (⊤ : WithTop ℝ))) fun arr0 =>
    Comp.foldlM
      (fun (arr : Fin n → WithTop ℝ) (item : Fin n × WithTop ℝ) =>
        Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
        Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
          Comp.emit .arrayWrite (Function.update arr item.1 m))
      arr0 initList

theorem reduceTopSeedOffers_spec (n : ℕ)
    (initList : List (Fin n × WithTop ℝ)) :
    let res := (reduceTopSeedOffers n initList).val
    (∀ (x : Fin n) (v : WithTop ℝ), (x, v) ∈ initList → res x ≤ (v : WithTop ℝ)) ∧
    (∀ (x : Fin n) (c : WithTop ℝ),
      (∀ (v : WithTop ℝ), (x, v) ∈ initList → c ≤ (v : WithTop ℝ)) → c ≤ res x) ∧
    (reduceTopSeedOffers n initList).cost ≤ n + 5 * initList.length := by
  let step : (Fin n → WithTop ℝ) → Fin n × WithTop ℝ → Comp (Fin n → WithTop ℝ) :=
    fun arr item =>
      Comp.bind (Comp.emit .arrayRead (arr item.1)) fun cur =>
      Comp.bind (KeyEntry.compWithTopMin cur (item.2 : WithTop ℝ)) fun m =>
        Comp.emit .arrayWrite (Function.update arr item.1 m)
  have hfold : ∀ (ls : List (Fin n × WithTop ℝ)) (arr : Fin n → WithTop ℝ),
      let r := (Comp.foldlM step arr ls).val
      (∀ x, r x ≤ arr x) ∧
      (∀ x v, (x, v) ∈ ls → r x ≤ (v : WithTop ℝ)) ∧
      (∀ x c, c ≤ arr x → (∀ v, (x, v) ∈ ls → c ≤ (v : WithTop ℝ)) → c ≤ r x) ∧
      (Comp.foldlM step arr ls).cost = 5 * ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      exact ⟨fun _ => le_refl _, (fun _ _ h => by cases h), fun _ _ h _ => h, by simp [Comp.foldlM]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr hd.1 (min (arr hd.1) (hd.2 : WithTop ℝ)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      have hsc : (step arr hd).cost = 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost]
      have hrec := ih (step arr hd).val
      simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', List.length_cons]
      refine ⟨?_, ?_, ?_, by omega⟩
      · intro x
        refine (hrec.1 x).trans ?_
        rw [hsv]
        by_cases hx : x = hd.1
        · subst hx; rw [Function.update_self]; exact min_le_left _ _
        · rw [Function.update_of_ne hx]
      · intro x v hmem
        rcases List.mem_cons.mp hmem with h | htl
        · cases h
          refine (hrec.1 x).trans ?_
          rw [hsv, Function.update_self]; exact min_le_right _ _
        · exact hrec.2.1 x v htl
      · intro x c hca hcls
        apply hrec.2.2.1 x c
        · rw [hsv]
          by_cases hx : x = hd.1
          · subst hx; rw [Function.update_self]
            exact le_min hca (hcls hd.2 (List.mem_cons_self ..))
          · rw [Function.update_of_ne hx]; exact hca
        · intro v hv; exact hcls v (List.mem_cons_of_mem _ hv)
  have hf := hfold initList (fun _ => ⊤)
  unfold reduceTopSeedOffers
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨hf.2.1, fun x c hc => hf.2.2.1 x c le_top hc, ?_⟩
  change n + (Comp.foldlM step (fun _ => ⊤) initList).cost ≤ _
  omega



end SSSP.Outer
