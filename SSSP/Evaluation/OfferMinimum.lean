import SSSP.Evaluation.SlotDefs
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

noncomputable def offerMinimum {n : ℕ} (x : Fin n) : List (Fin n × ℝ) → WithTop ℝ
  | [] => ⊤
  | (y,d) :: rest => if y = x then min (d : WithTop ℝ) (offerMinimum x rest) else offerMinimum x rest

theorem offerMinimum_le_member {n : ℕ} (x : Fin n) (offers : List (Fin n × ℝ)) :
    ∀ d, (x,d) ∈ offers → offerMinimum x offers ≤ (d : WithTop ℝ) := by
  induction offers with
  | nil => intro d h; cases h
  | cons p rest ih =>
    intro d hm
    rcases List.mem_cons.mp hm with hp | hp
    · cases hp
      simp only [offerMinimum,↓reduceIte]
      exact min_le_left _ _
    · simp only [offerMinimum]
      split_ifs
      · exact (min_le_right _ _).trans (ih d hp)
      · exact ih d hp

theorem le_offerMinimum {n : ℕ} (x : Fin n) (offers : List (Fin n × ℝ)) (c : WithTop ℝ)
    (hc : ∀ d, (x,d) ∈ offers → c ≤ (d : WithTop ℝ)) : c ≤ offerMinimum x offers := by
  induction offers with
  | nil => exact le_top
  | cons p rest ih =>
    simp only [offerMinimum]
    have ht := ih (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    split_ifs with hp
    · exact le_min (hc p.2 (by simp only [← hp,List.mem_cons,Prod.mk.eta,true_or])) ht
    · exact ht

theorem reduceInitOffers_eq_offerMinimum {phys : Multigraph} (D : StateGraph phys)
    (offers : List (Fin D.N × ℝ)) (x : Fin D.N) :
    (reduceInitOffers D offers).val x = offerMinimum x offers := by
  have hs := reduceInitOffers_spec D offers
  exact le_antisymm (le_offerMinimum x offers _ (hs.1 x))
    (hs.2.1 x _ (offerMinimum_le_member x offers))

theorem offerMinimum_attained {n : ℕ} (x : Fin n) (offers : List (Fin n × ℝ)) (d : ℝ)
    (hd : offerMinimum x offers = (d : WithTop ℝ)) : (x,d) ∈ offers := by
  induction offers with
  | nil => cases hd
  | cons p rest ih =>
    simp only [offerMinimum] at hd
    split_ifs at hd with hp
    · by_cases hle : (p.2 : WithTop ℝ) ≤ offerMinimum x rest
      · rw [min_eq_left hle] at hd
        have hv : p.2 = d := WithTop.coe_injective hd
        exact List.mem_cons.mpr (Or.inl (by cases p; simp_all))
      · rw [min_eq_right (le_of_not_ge hle)] at hd
        exact List.mem_cons_of_mem _ (ih hd)
    · exact List.mem_cons_of_mem _ (ih hd)

theorem reduceInitOffers_attained {phys : Multigraph} (D : StateGraph phys)
    (offers : List (Fin D.N × ℝ)) (x : Fin D.N) (d : ℝ)
    (hd : (reduceInitOffers D offers).val x = (d : WithTop ℝ)) : (x,d) ∈ offers := by
  rw [reduceInitOffers_eq_offerMinimum] at hd
  exact offerMinimum_attained x offers d hd

end SSSP.Evaluation
