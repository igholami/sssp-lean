import SSSP.Primitives.SplitFindmin
import SSSP.Model.CostModel
import SSSP.Primitives.FoldProperties
import Mathlib.Tactic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
    (reduceSeedOffers n initList).cost ≤ n + 10 * initList.length+1 := by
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
      (Comp.foldlM step arr ls).cost = 10 * ls.length+1 := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      simp only [Fold.nil_val]
      exact ⟨fun _ => le_refl _, (fun _ _ h => by cases h), fun _ _ h _ => h, by simp [Comp.foldlM]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr hd.1 (min (arr hd.1) (hd.2 : WithTop ℝ)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      have hsc : (step arr hd).cost = 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost]
      have hrec := ih (step arr hd).val
      simp only [Fold.cons_val,List.length_cons]
      have hcost : (Comp.foldlM step arr (hd::tl)).cost=10*(tl.length+1)+1 :=by
        rw [Comp.foldlM]
        simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_cost,Comp.emit_val]
        rw [hsc]
        have hh:=hrec.2.2.2
        omega
      refine ⟨?_, ?_, ?_, hcost⟩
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
    (reduceTopSeedOffers n initList).cost ≤ n + 10 * initList.length+1 := by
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
      (Comp.foldlM step arr ls).cost = 10 * ls.length+1 := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      simp only [Fold.nil_val]
      exact ⟨fun _ => le_refl _, (fun _ _ h => by cases h), fun _ _ h _ => h, by simp [Comp.foldlM]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr hd.1 (min (arr hd.1) (hd.2 : WithTop ℝ)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, KeyEntry.compWithTopMin_val]
      have hsc : (step arr hd).cost = 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_cost, KeyEntry.compWithTopMin_cost]
      have hrec := ih (step arr hd).val
      simp only [Fold.cons_val,List.length_cons]
      have hcost : (Comp.foldlM step arr (hd::tl)).cost=10*(tl.length+1)+1 :=by
        rw [Comp.foldlM]
        simp only [Comp.bind_cost',Comp.emit_bindProduced_cost,Comp.emit_cost,Comp.emit_val]
        rw [hsc]
        have hh:=hrec.2.2.2
        omega
      refine ⟨?_, ?_, ?_, hcost⟩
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



theorem reduceSeedOffers_attained {n : ℕ} (offers : List (Fin n × ℝ)) (x : Fin n) (d : ℝ)
    (hd : (reduceSeedOffers n offers).val x = (d : WithTop ℝ)) : (x,d) ∈ offers := by
  classical
  let S := offers.toFinset.filter fun p => p.1 = x
  have hs : S.Nonempty := by
    by_contra hn
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have ht := (reduceSeedOffers_spec n offers).2.1 x (⊤ : WithTop ℝ) (by
      intro value hv
      have hm : (x,value) ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,rfl⟩
      rw [hempty] at hm
      cases hm)
    rw [hd] at ht
    simpa using ht
  let values := S.image Prod.snd
  have hv : values.Nonempty := hs.image _
  let m := values.min' hv
  have hmm : m ∈ values := Finset.min'_mem values hv
  obtain ⟨p,hp,hpm⟩ := Finset.mem_image.mp hmm
  have hpx := (Finset.mem_filter.mp hp).2
  have hpl := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
  have hmOffer : (x,m) ∈ offers := by
    rcases p with ⟨px,pv⟩
    dsimp only at hpx hpm
    simpa only [hpx,hpm] using hpl
  have hupper := (reduceSeedOffers_spec n offers).1 x m hmOffer
  have hlower : (m : WithTop ℝ) ≤ (reduceSeedOffers n offers).val x := by
    apply (reduceSeedOffers_spec n offers).2.1 x (m : WithTop ℝ)
    intro value hvalue
    have hmem : (x,value) ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvalue,rfl⟩
    have himage : value ∈ values := Finset.mem_image_of_mem Prod.snd hmem
    exact WithTop.coe_le_coe.mpr (Finset.min'_le values value himage)
  have heq := (le_antisymm hlower hupper).trans hd
  have hmd : m = d := WithTop.coe_inj.mp heq
  simpa only [hmd] using hmOffer


end SSSP.Outer
