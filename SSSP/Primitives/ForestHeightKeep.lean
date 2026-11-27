import SSSP.Primitives.DependentTableValues
import SSSP.Primitives.TreeForest

/-! Mark roots, terminals and changes of actual stored real height. Equality
uses two executed order comparisons. No integer class conversion is needed. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def compareRealUnequal (a b : ℝ) : Comp Bool :=
  Comp.bind (Comp.realLt a b) fun less =>
  Comp.bind (Comp.realLt b a) fun greater => Comp.emit .wordBit (less || greater)

@[simp] theorem compareRealUnequal_val (a b : ℝ) :
    (compareRealUnequal a b).val = decide (a≠b) := by
  by_cases he : a=b
  · subst b
    simp [compareRealUnequal,Comp.realLt,Comp.bind_val',Comp.emit_val]
  · rcases lt_or_gt_of_ne he with h | h
    · have hn : ¬b<a := (not_lt_of_ge h.le)
      simp [compareRealUnequal,Comp.realLt,Comp.bind_val',Comp.emit_val,h,hn,he]
    · have hn : ¬a<b := (not_lt_of_ge h.le)
      simp [compareRealUnequal,Comp.realLt,Comp.bind_val',Comp.emit_val,h,hn,he]

@[simp] theorem compareRealUnequal_cost (a b : ℝ) : (compareRealUnequal a b).cost = 3 := by
  simp [compareRealUnequal,Comp.bind_cost',Comp.realLt,Comp.emit_cost]

noncomputable def forestHeightKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) : Bool :=
  if terminal u then true else match parent u with
    | none => true
    | some p => decide (height u≠height p)

noncomputable def testForestHeightKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (terminal u)) fun marked =>
  Comp.bind (Comp.emit .branch marked) fun marked =>
    if marked then Comp.pure true else
      Comp.bind (Comp.emit .arrayRead (parent u)) fun parentId =>
      Comp.bind (Comp.emit .branch parentId) fun parentId => match parentId with
        | none => Comp.pure true
        | some p => Comp.bind (Comp.emit .arrayRead (height u)) fun own =>
            Comp.bind (Comp.emit .arrayRead (height p)) fun above => compareRealUnequal own above

@[simp] theorem testForestHeightKeep_val {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) :
    (testForestHeightKeep parent terminal height u).val = forestHeightKeep parent terminal height u := by
  simp only [testForestHeightKeep,Comp.bind_val',Comp.emit_val,forestHeightKeep]
  cases terminal u <;> cases parent u <;> simp [Comp.bind_val',Comp.emit_val]

 theorem testForestHeightKeep_cost {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) :
    (testForestHeightKeep parent terminal height u).cost ≤ 9 := by
  simp only [testForestHeightKeep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases terminal u <;> cases parent u <;>
    simp [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

noncomputable def buildForestHeightKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) :
    Comp {keep : Fin k → Bool //∀u,keep u=forestHeightKeep parent terminal height u} :=
  let table := buildDependentTable (testForestHeightKeep parent terminal height)
  ⟨⟨table.val,by intro u;rw [buildDependentTable_val,testForestHeightKeep_val]⟩,table.trace⟩

 theorem buildForestHeightKeep_cost {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) :
    (buildForestHeightKeep parent terminal height).cost ≤ 11*k := by
  have h : ∀nodes : List (Fin k),
      (nodes.map (fun u => (testForestHeightKeep parent terminal height u).cost)).sum ≤ 9*nodes.length := by
    intro nodes
    induction nodes with
    | nil => rfl
    | cons u rest ih =>
      have ht := testForestHeightKeep_cost parent terminal height u
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hh := h (List.finRange k)
  simp only [List.length_finRange] at hh
  change (buildDependentTable _).cost ≤ _
  rw [buildDependentTable_cost]
  omega

 theorem forestHeightKeep_terminal {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) (hu : terminal u=true) :
    forestHeightKeep parent terminal height u=true := by simp [forestHeightKeep,hu]

 theorem forestHeightKeep_root {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k) (hu : parent u=none) :
    forestHeightKeep parent terminal height u=true := by cases terminal u <;> simp [forestHeightKeep,hu]

 theorem forestHeightKeep_false_parent {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (height : Fin k → ℝ) (u : Fin k)
    (hu : forestHeightKeep parent terminal height u=false) :
    ∃p,parent u=some p ∧ height u=height p := by
  cases ht : terminal u with
  | true => simp [forestHeightKeep,ht] at hu
  | false =>
    cases hp : parent u with
    | none => simp [forestHeightKeep,ht,hp] at hu
    | some p => exact ⟨p,rfl,by simpa [forestHeightKeep,ht,hp] using hu⟩

 theorem nearestKept_height {k : ℕ} (raw : RootedForest k)
    (terminal : Fin k → Bool) (height : Fin k → ℝ)
    (keep : Fin k → Bool) (hkeep : ∀u,keep u=forestHeightKeep raw.parent terminal height u)
    (nearest : Fin k → Option (Fin k))
    (hrec : ∀u,nearest u=if keep u then some u else (raw.parent u).bind nearest)
    (u v : Fin k) (huv : nearest u=some v) : height v=height u := by
  induction hd : raw.depth u using Nat.strong_induction_on generalizing u v with
  | h depth ih =>
    by_cases hk : keep u=true
    · have hh := hrec u
      simp only [hk,if_true] at hh
      have hv : u=v := Option.some.inj (hh.symm.trans huv)
      subst v
      rfl
    · have hf : keep u=false := Bool.eq_false_iff.mpr hk
      obtain ⟨p,hp,hheight⟩ := forestHeightKeep_false_parent raw.parent terminal height u ((hkeep u).symm.trans hf)
      have hparent := raw.depth_parent u p hp
      have hlt : raw.depth p<depth := by omega
      have heq : nearest u=nearest p := by
        simpa only [hf,Bool.false_eq_true,if_false,hp,Option.bind_some] using hrec u
      exact (ih (raw.depth p) hlt p v (heq.symm.trans huv) rfl).trans hheight.symm

end SSSP.Primitives
