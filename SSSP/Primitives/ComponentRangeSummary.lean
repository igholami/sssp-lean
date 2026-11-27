import SSSP.Model.CostModel

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure ComponentRangeEntry (n : ℕ) where
  seed : Fin n
  lower : ℝ
  upper : ℝ

noncomputable def mergeComponentRange {n : ℕ} (v : Fin n) (lower upper : ℝ)
    (old : Option (ComponentRangeEntry n)) : Comp (ComponentRangeEntry n) :=
  Comp.bind (Comp.emit .branch old) fun previous =>
    match previous with
    | none => Comp.emitN .arrayWrite 3 ⟨v,lower,upper⟩
    | some previous =>
      Comp.bind (Comp.realLe lower previous.lower) fun newMinimum =>
        Comp.bind (Comp.emit .branch newMinimum) fun chooseNew =>
          Comp.bind (Comp.realMax upper previous.upper) fun maximum =>
            Comp.emitN .arrayWrite 3
              ⟨if chooseNew then v else previous.seed,
               if chooseNew then lower else previous.lower,maximum⟩

theorem mergeComponentRange_cost {n : ℕ} (v : Fin n) (lower upper : ℝ)
    (old : Option (ComponentRangeEntry n)) : (mergeComponentRange v lower upper old).cost ≤ 9 := by
  cases old <;> simp [mergeComponentRange,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,
    Comp.emit_val,Comp.realLe_cost,Comp.realMax_cost]

noncomputable def mergeComponentRangeSpec {n : ℕ} (v : Fin n) (lower upper : ℝ) :
    Option (ComponentRangeEntry n) → ComponentRangeEntry n
  | none => ⟨v,lower,upper⟩
  | some old => ⟨if lower ≤ old.lower then v else old.seed,min lower old.lower,max upper old.upper⟩

@[simp] theorem mergeComponentRange_val {n : ℕ} (v : Fin n) (lower upper : ℝ)
    (old : Option (ComponentRangeEntry n)) :
    (mergeComponentRange v lower upper old).val = mergeComponentRangeSpec v lower upper old := by
  cases old with
  | none => rfl
  | some old =>
    by_cases h : lower ≤ old.lower
    · simp [mergeComponentRange,mergeComponentRangeSpec,h,Comp.bind_val',Comp.emit_val,
        Comp.emitN_val,Comp.realLe,Comp.realMax_val,min_eq_left h]
    · simp [mergeComponentRange,mergeComponentRangeSpec,h,Comp.bind_val',Comp.emit_val,
        Comp.emitN_val,Comp.realLe,Comp.realMax_val,min_eq_right (le_of_not_ge h)]

def ComponentRangeSpec {n k : ℕ} (key : Fin n → Fin k)
    (lower upper : Fin n → ℝ) (vs : List (Fin n)) (component : Fin k) :
    Option (ComponentRangeEntry n) → Prop
  | none => ∀ v ∈ vs, key v ≠ component
  | some entry =>
      entry.seed ∈ vs ∧ key entry.seed = component ∧ entry.lower = lower entry.seed ∧
      (∀ v ∈ vs, key v = component → entry.lower ≤ lower v) ∧
      (∀ v ∈ vs, key v = component → upper v ≤ entry.upper) ∧
      ∃ v ∈ vs, key v = component ∧ entry.upper = upper v

theorem mergeComponentRange_correct {n k : ℕ} (key : Fin n → Fin k)
    (lower upper : Fin n → ℝ) (vs : List (Fin n)) (v : Fin n)
    (old : Option (ComponentRangeEntry n))
    (ho : ComponentRangeSpec key lower upper vs (key v) old) :
    ComponentRangeSpec key lower upper (v :: vs) (key v)
      (some (mergeComponentRange v (lower v) (upper v) old).val) := by
  rw [mergeComponentRange_val]
  cases old with
  | none =>
    refine ⟨List.mem_cons_self,rfl,rfl,?_,?_,v,List.mem_cons_self,rfl,rfl⟩
    · intro w hw he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact False.elim (ho w hw he)
    · intro w hw he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact False.elim (ho w hw he)
  | some old =>
    obtain ⟨hseed,hkey,hvalue,hmin,hmax,u,hu,hukey,huvalue⟩ := ho
    simp only [mergeComponentRangeSpec,ComponentRangeSpec]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · split_ifs <;> simp [hseed]
    · split_ifs <;> first | rfl | exact hkey
    · by_cases h : lower v ≤ old.lower
      · rw [if_pos h,min_eq_left h]
      · rw [if_neg h,min_eq_right (le_of_not_ge h)]
        exact hvalue
    · intro w hw he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hmin w hw he)
    · intro w hw he
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_max_left _ _
      · exact (hmax w hw he).trans (le_max_right _ _)
    · by_cases h : upper v ≤ old.upper
      · exact ⟨u,List.mem_cons_of_mem _ hu,hukey,(max_eq_right h).trans huvalue⟩
      · exact ⟨v,List.mem_cons_self,rfl,max_eq_left (le_of_not_ge h)⟩

noncomputable def buildComponentRanges {n k : ℕ} (key : Fin n → Fin k)
    (lower upper : Fin n → ℝ) : List (Fin n) → Comp (Fin k → Option (ComponentRangeEntry n))
  | [] => Comp.emitN .arrayWrite k (fun _ => none)
  | v :: vs => Comp.bind (buildComponentRanges key lower upper vs) fun summaries =>
      Comp.bind (Comp.emit .arrayRead (key v)) fun component =>
        Comp.bind (Comp.emitN .arrayRead 2 (lower v,upper v)) fun values =>
          Comp.bind (Comp.emit .arrayRead (summaries component)) fun old =>
            Comp.bind (mergeComponentRange v values.1 values.2 old) fun summary =>
              Comp.emit .arrayWrite (Function.update summaries component (some summary))

theorem buildComponentRanges_cost {n k : ℕ} (key : Fin n → Fin k)
    (lower upper : Fin n → ℝ) (vs : List (Fin n)) :
    (buildComponentRanges key lower upper vs).cost ≤ k + 14 * vs.length := by
  induction vs with
  | nil => simp [buildComponentRanges]
  | cons v vs ih =>
    have hm := mergeComponentRange_cost v (lower v) (upper v)
      ((buildComponentRanges key lower upper vs).val (key v))
    simp only [buildComponentRanges,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,
      Comp.emit_val,Comp.emitN_val,List.length_cons]
    omega

theorem buildComponentRanges_correct {n k : ℕ} (key : Fin n → Fin k)
    (lower upper : Fin n → ℝ) (vs : List (Fin n)) :
    ∀ c, ComponentRangeSpec key lower upper vs c ((buildComponentRanges key lower upper vs).val c) := by
  induction vs with
  | nil => intro c; simp [buildComponentRanges,ComponentRangeSpec]
  | cons v vs ih =>
    intro c
    simp only [buildComponentRanges,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
    by_cases hc : c = key v
    · subst c
      rw [Function.update_self]
      exact mergeComponentRange_correct key lower upper vs v _ (ih (key v))
    · rw [Function.update_of_ne hc]
      have ho := ih c
      cases hs : (buildComponentRanges key lower upper vs).val c with
      | none =>
        simp only [hs,ComponentRangeSpec] at ho ⊢
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact fun h => hc h.symm
        · exact ho w hw
      | some old =>
        simp only [hs,ComponentRangeSpec] at ho ⊢
        obtain ⟨hseed,hkey,hvalue,hmin,hmax,u,hu,hukey,huvalue⟩ := ho
        refine ⟨List.mem_cons_of_mem _ hseed,hkey,hvalue,?_,?_,u,List.mem_cons_of_mem _ hu,hukey,huvalue⟩
        · intro w hw he
          rcases List.mem_cons.mp hw with rfl | hw
          · exact False.elim (hc he.symm)
          · exact hmin w hw he
        · intro w hw he
          rcases List.mem_cons.mp hw with rfl | hw
          · exact False.elim (hc he.symm)
          · exact hmax w hw he

end SSSP.Primitives
