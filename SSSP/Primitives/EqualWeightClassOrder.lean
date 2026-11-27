import SSSP.Primitives.EqualWeightClasses

/-! Order semantics for the class counter used by the small-stream backend.
Equal weights share a key; strict key order agrees with strict real order.
These are specifications of the implemented counter, not cost assumptions. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def equalWeightClassSpec (current : ℕ) (previous : Option ℝ) : List ℝ → List (ℕ×ℝ)
  | [] => []
  | weight::rest =>
      let key := (nextEqualWeightClass current previous weight).val
      (key,weight)::equalWeightClassSpec key (some weight) rest

@[simp] theorem equalWeightClassSpec_weights (current : ℕ) (previous : Option ℝ) (weights : List ℝ) :
    (equalWeightClassSpec current previous weights).map Prod.snd = weights := by
  induction weights generalizing current previous with
  | nil => rfl
  | cons w rest ih => simp only [equalWeightClassSpec,List.map_cons,ih]

 theorem equalWeightClassSpec_lower (current : ℕ) (previous : Option ℝ)
    (weights : List ℝ) (entry : ℕ×ℝ) (he : entry ∈ equalWeightClassSpec current previous weights) :
    current ≤ entry.1 := by
  induction weights generalizing current previous with
  | nil => simp [equalWeightClassSpec] at he
  | cons w rest ih =>
      rcases List.mem_cons.mp he with rfl | hm
      · exact (nextEqualWeightClass_bound current previous w).1
      · exact (nextEqualWeightClass_bound current previous w).1.trans (ih _ _ hm)

 theorem equalWeightClassSpec_previous (current : ℕ) (old : ℝ) (weights : List ℝ)
    (sorted : weights.Pairwise (· ≤ ·)) (lower : ∀w ∈ weights,old ≤ w)
    (entry : ℕ×ℝ) (he : entry ∈ equalWeightClassSpec current (some old) weights) :
    entry.1 = current ↔ entry.2 = old := by
  induction weights generalizing current old with
  | nil => simp [equalWeightClassSpec] at he
  | cons w rest ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp sorted
      have how := lower w List.mem_cons_self
      by_cases hstrict : old < w
      · have hk : (nextEqualWeightClass current (some old) w).val = current+1 := by
          simp only [nextEqualWeightClass_val,hstrict,↓reduceIte]
        change entry ∈ ((nextEqualWeightClass current (some old) w).val,w)::
          equalWeightClassSpec (nextEqualWeightClass current (some old) w).val (some w) rest at he
        rw [hk] at he
        rcases List.mem_cons.mp he with rfl | hm
        · constructor
          · intro h;omega
          · intro h;linarith
        · have hkey := equalWeightClassSpec_lower (current+1) (some w) rest entry hm
          have hmem : entry.2 ∈ rest := by
            rw [←equalWeightClassSpec_weights (current+1) (some w) rest]
            exact List.mem_map.mpr ⟨entry,hm,rfl⟩
          have hweight := hhead entry.2 hmem
          constructor
          · intro h;omega
          · intro h;rw [h] at hweight;linarith
      · have heq : old = w := le_antisymm how (le_of_not_gt hstrict)
        subst old
        change entry ∈ ((nextEqualWeightClass current (some w) w).val,w)::
          equalWeightClassSpec (nextEqualWeightClass current (some w) w).val (some w) rest at he
        rw [nextEqualWeightClass_tie] at he
        rcases List.mem_cons.mp he with rfl | hm
        · simp
        · exact ih current w htail (fun z hz => hhead z hz) hm

def SameClassOrder (a b : ℕ×ℝ) : Prop :=
  (a.1 ≤ b.1 ↔ a.2 ≤ b.2) ∧ (b.1 ≤ a.1 ↔ b.2 ≤ a.2)

 theorem equalWeightClassSpec_pairwise (current : ℕ) (previous : Option ℝ) (weights : List ℝ)
    (sorted : weights.Pairwise (· ≤ ·)) :
    (equalWeightClassSpec current previous weights).Pairwise SameClassOrder := by
  induction weights generalizing current previous with
  | nil => exact List.Pairwise.nil
  | cons w rest ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp sorted
      rw [equalWeightClassSpec,List.pairwise_cons]
      constructor
      · intro entry hm
        have hkey := equalWeightClassSpec_lower (nextEqualWeightClass current previous w).val (some w) rest entry hm
        have hmem : entry.2 ∈ rest := by
          rw [←equalWeightClassSpec_weights (nextEqualWeightClass current previous w).val (some w) rest]
          exact List.mem_map.mpr ⟨entry,hm,rfl⟩
        have hweight := hhead entry.2 hmem
        have heq := equalWeightClassSpec_previous (nextEqualWeightClass current previous w).val w rest htail
          (fun z hz => hhead z hz) entry hm
        constructor
        · exact ⟨fun _ => hweight,fun _ => hkey⟩
        · constructor
          · intro h
            exact le_of_eq (heq.mp (le_antisymm h hkey))
          · intro h
            exact le_of_eq (heq.mpr (le_antisymm h hweight))
      · exact ih _ _ htail

 theorem sameClassOrder_of_pairwise {entries : List (ℕ×ℝ)} (h : entries.Pairwise SameClassOrder)
    {a b : ℕ×ℝ} (ha : a ∈ entries) (hb : b ∈ entries) : SameClassOrder a b := by
  induction entries with
  | nil => simp at ha
  | cons x rest ih =>
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | ha
      · rcases List.mem_cons.mp hb with rfl | hb
        · constructor <;> simp
        · exact hhead b hb
      · have haRest : a ∈ rest := ha
        rcases List.mem_cons.mp hb with hbx | hb
        · subst b
          exact ⟨(hhead a haRest).2,(hhead a haRest).1⟩
        · exact ih htail haRest hb

 theorem equalWeightClassSpec_same_key (current : ℕ) (previous : Option ℝ) (weights : List ℝ)
    (sorted : weights.Pairwise (· ≤ ·)) {a b : ℕ×ℝ}
    (ha : a ∈ equalWeightClassSpec current previous weights)
    (hb : b ∈ equalWeightClassSpec current previous weights) : a.1 = b.1 ↔ a.2 = b.2 := by
  have h := sameClassOrder_of_pairwise (equalWeightClassSpec_pairwise current previous weights sorted) ha hb
  constructor
  · intro he
    exact le_antisymm (h.1.mp (le_of_eq he)) (h.2.mp (le_of_eq he.symm))
  · intro he
    exact le_antisymm (h.1.mpr (le_of_eq he)) (h.2.mpr (le_of_eq he.symm))

 theorem equalWeightClassSpec_strict (current : ℕ) (previous : Option ℝ) (weights : List ℝ)
    (sorted : weights.Pairwise (· ≤ ·)) {a b : ℕ×ℝ}
    (ha : a ∈ equalWeightClassSpec current previous weights)
    (hb : b ∈ equalWeightClassSpec current previous weights) : a.1 < b.1 ↔ a.2 < b.2 := by
  have h := sameClassOrder_of_pairwise (equalWeightClassSpec_pairwise current previous weights sorted) ha hb
  constructor
  · intro he
    apply lt_of_not_ge
    intro hw
    have hk := h.2.mpr hw
    omega
  · intro he
    apply lt_of_not_ge
    intro hk
    exact (not_le_of_gt he) (h.2.mp hk)

end SSSP.Primitives
