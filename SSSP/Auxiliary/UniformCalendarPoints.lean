import SSSP.Auxiliary.SharedCalendarMergeOrder
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model

noncomputable def growUniformCalendarPoints (width : ℝ) : ℕ → ℝ → Comp (List ℝ)
  | 0, _ => Comp.pure []
  | n+1, time =>
    Comp.bind (Comp.realAdd time width) fun next =>
    Comp.bind (growUniformCalendarPoints width n next) fun rest =>
      Comp.emit .arrayWrite (time :: rest)

theorem growUniformCalendarPoints_val (width : ℝ) (count : ℕ) (time : ℝ) :
    (growUniformCalendarPoints width count time).val =
      List.ofFn (fun i : Fin count => time + (i.val : ℝ) * width) := by
  induction count generalizing time with
  | zero => simp [growUniformCalendarPoints]
  | succ n ih =>
    simp only [growUniformCalendarPoints,Comp.bind_val',Comp.realAdd_val,Comp.emit_val,ih,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem growUniformCalendarPoints_cost (width : ℝ) (count : ℕ) (time : ℝ) :
    (growUniformCalendarPoints width count time).cost = 2 * count := by
  induction count generalizing time with
  | zero => rfl
  | succ n ih =>
    simp only [growUniformCalendarPoints,Comp.bind_cost',Comp.bind_val',Comp.realAdd,Comp.emit_cost,Comp.emit_val,ih]
    omega

noncomputable def buildUniformCalendarPoints (width : ℝ) (count : ℕ) : Comp (List ℝ) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) (growUniformCalendarPoints width count)

theorem buildUniformCalendarPoints_val (width : ℝ) (count : ℕ) :
    (buildUniformCalendarPoints width count).val = List.ofFn (fun i : Fin count => (i.val : ℝ) * width) := by
  simp only [buildUniformCalendarPoints,Comp.bind_val',Comp.emit_val,growUniformCalendarPoints_val,zero_add]

theorem buildUniformCalendarPoints_cost (width : ℝ) (count : ℕ) :
    (buildUniformCalendarPoints width count).cost = 1 + 2 * count := by
  simp only [buildUniformCalendarPoints,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,growUniformCalendarPoints_cost]

theorem buildUniformCalendarPoints_sorted (width : ℝ) (count : ℕ) (hw : 0 < width) :
    (buildUniformCalendarPoints width count).val.Pairwise (· < ·) := by
  rw [buildUniformCalendarPoints_val]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hw

theorem buildUniformCalendarPoints_aligned (width : ℝ) (count : ℕ) :
    ∀ t ∈ (buildUniformCalendarPoints width count).val, ∃ j : ℕ, t = (j : ℝ) * width := by
  intro t ht
  rw [buildUniformCalendarPoints_val] at ht
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
  exact ⟨i.val,hi.symm⟩

theorem buildUniformCalendarPoints_bound (width : ℝ) (count : ℕ) (hw : 0 < width) :
    ∀ t ∈ (buildUniformCalendarPoints width (count+1)).val, t ≤ (count : ℝ) * width := by
  intro t ht
  rw [buildUniformCalendarPoints_val] at ht
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ht
  rw [← hi]
  apply mul_le_mul_of_nonneg_right _ hw.le
  exact_mod_cast (show i.val ≤ count by have := i.isLt; omega)
end SSSP.Auxiliary
