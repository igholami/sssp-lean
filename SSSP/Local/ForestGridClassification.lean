import SSSP.Local.GridClassification

/-! Actual classification of positive heights stored in a returned forest.
Zero/unused nodes receive no class. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def classifyForestHeights {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ) :
    List (Fin k) → (Fin k → Option ℕ) → Comp (Fin k → Option ℕ)
  | [],out => Comp.pure out
  | u::rest,out => Comp.bind (Comp.emit .arrayRead (height u)) fun h =>
      Comp.bind (Comp.realLt 0 h) fun positive =>
      Comp.bind (Comp.emit .branch positive) fun positive =>
        if positive then Comp.bind (classifyStoredGrid grid 0 grid.len h) fun classId =>
          Comp.bind (Comp.emit .arrayWrite (Function.update out u (some classId)))
            (classifyForestHeights grid height rest)
        else Comp.bind (Comp.emit .arrayWrite (Function.update out u none))
            (classifyForestHeights grid height rest)

 theorem classifyForestHeights_val {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ)
    (nodes : List (Fin k)) (out : Fin k → Option ℕ) (u : Fin k) :
    (classifyForestHeights grid height nodes out).val u=
      if u∈nodes then (if 0<height u then some (classifyStoredGrid grid 0 grid.len (height u)).val else none) else out u := by
  induction nodes generalizing out with
  | nil => simp [classifyForestHeights]
  | cons v rest ih =>
    simp only [classifyForestHeights,Comp.bind_val',Comp.emit_val,Comp.realLt]
    by_cases hp : 0<height v <;> simp only [hp,decide_true,decide_false,Bool.false_eq_true,
      if_true,if_false,Comp.bind_val',Comp.emit_val,ih]
    all_goals
      by_cases hm : u∈rest
      · simp [hm]
      · by_cases he : u=v
        · subst v; simp [hm,hp,Function.update_self]
        · simp [hm,he,Function.update_of_ne he]

 theorem classifyForestHeights_cost {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ)
    (nodes : List (Fin k)) (out : Fin k → Option ℕ) :
    (classifyForestHeights grid height nodes out).cost ≤
      (20+32*(Nat.clog 2 (grid.len+2)+1))*nodes.length := by
  induction nodes generalizing out with
  | nil => rfl
  | cons u rest ih =>
    have hc := classifyStoredGrid_cost grid 0 grid.len (height u)
    simp only [Nat.sub_zero] at hc
    simp only [classifyForestHeights,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt]
    by_cases hp : 0<height u
    · have ht := ih (Function.update out u (some (classifyStoredGrid grid 0 grid.len (height u)).val))
      simp [hp,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons,Nat.mul_add]
      simp only [Nat.mul_add,Nat.mul_one] at ht
      omega
    · have ht := ih (Function.update out u none)
      simp [hp,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons,Nat.mul_add]
      simp only [Nat.mul_add,Nat.mul_one] at ht
      omega

noncomputable def buildForestHeightClasses {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ) :
    Comp (Fin k → Option ℕ) :=
  Comp.bind (Comp.emitN .arrayWrite k (fun _=>none)) fun out =>
    classifyForestHeights grid height (List.finRange k) out

 theorem buildForestHeightClasses_val {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ) (u : Fin k) :
    (buildForestHeightClasses grid height).val u=
      if 0<height u then some (classifyStoredGrid grid 0 grid.len (height u)).val else none := by
  simp only [buildForestHeightClasses,Comp.bind_val',classifyForestHeights_val,List.mem_finRange,if_true]

 theorem buildForestHeightClasses_correct {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ)
    (u : Fin k) (i : Fin grid.len) (hp : 0<height u)
    (hx : grid.base i≤height u) (hu : height u<2*grid.base i) :
    (buildForestHeightClasses grid height).val u=some i.val := by
  rw [buildForestHeightClasses_val,if_pos hp]
  congr 1
  exact classifyStoredGrid_correct grid 0 grid.len (height u) i hx hu (Nat.zero_le _) (Nat.le_of_lt i.isLt)

 theorem buildForestHeightClasses_cost {k : ℕ} (grid : DoublingGrid) (height : Fin k → ℝ) :
    (buildForestHeightClasses grid height).cost≤(21+32*(Nat.clog 2 (grid.len+2)+1))*k := by
  have h := classifyForestHeights_cost grid height (List.finRange k) (fun _=>none)
  simp only [List.length_finRange] at h
  simp only [buildForestHeightClasses,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  nlinarith

end SSSP.Local
