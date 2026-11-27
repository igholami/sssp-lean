import SSSP.Primitives.TreeForest
import SSSP.Primitives.ScalarGeneration

/-! Materialize depths for the augmented forest. Augmentation's `+1` and
root test are execution-time operations, rather than hidden table getters. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def augmentedDepthWord {k : ℕ} (F : RootedForest k)
    (vertex : Fin (k+1)) : Comp ℕ :=
  (Comp.emit .wordCmp (decide (vertex.val<k))).bindCertified fun compared comparison =>
  (Comp.emit .branch compared).bindCertified fun selected selection =>
    if yes : selected=true then
      have fits : vertex.val<k := by
        have tested : decide (vertex.val<k)=true :=by
          simpa only [Comp.emit_val] using comparison.symm.trans (selection.symm.trans yes)
        exact of_decide_eq_true tested
      Comp.bind (Comp.emit .arrayRead (F.depth ⟨vertex.val,fits⟩)) fun depth =>
        Comp.emit .wordAdd (depth+1)
    else Comp.emit .wordAdd (0:ℕ)

@[simp] theorem augmentedDepthWord_val {k : ℕ} (F : RootedForest k)
    (vertex : Fin (k+1)) :
    (augmentedDepthWord F vertex).val=F.augment.depth vertex := by
  by_cases h : vertex.val<k <;>
    simp [augmentedDepthWord,Comp.bindCertified,RootedForest.augment,h]

theorem augmentedDepthWord_cost {k : ℕ} (F : RootedForest k)
    (vertex : Fin (k+1)) : (augmentedDepthWord F vertex).cost≤4 := by
  by_cases h : vertex.val<k <;>
    simp [augmentedDepthWord,Comp.bindCertified,Comp.cost,Comp.bind,Comp.emit,h]

noncomputable def buildStoredAugmentedDepth {k : ℕ} (F : RootedForest k) : Comp (Array ℕ) :=
  (Comp.emit .wordAdd (k+1)).bindCertified fun size same =>
  Comp.bind (Comp.emit .call ()) fun _ =>
    generateStoredScalars .word 0 size (fun i => augmentedDepthWord F (Fin.cast same i))

@[simp] theorem buildStoredAugmentedDepth_val {k : ℕ} (F : RootedForest k) :
    (buildStoredAugmentedDepth F).val=
      (generateStoredScalars .word 0 (k+1) (augmentedDepthWord F)).val := by
  simp [buildStoredAugmentedDepth,Comp.bindCertified]

@[simp] theorem buildStoredAugmentedDepth_size {k : ℕ} (F : RootedForest k) :
    (buildStoredAugmentedDepth F).val.size=k+1 := by
  rw [buildStoredAugmentedDepth_val,generateStoredScalars_size]

@[simp] theorem buildStoredAugmentedDepth_at {k : ℕ} (F : RootedForest k)
    (vertex : Fin (k+1)) :
    (buildStoredAugmentedDepth F).val[vertex.val]'(by rw [buildStoredAugmentedDepth_size];exact vertex.isLt)=
      F.augment.depth vertex := by
  simp only [buildStoredAugmentedDepth_val,generateStoredScalars_at,augmentedDepthWord_val]

theorem buildStoredAugmentedDepth_cost {k : ℕ} (F : RootedForest k) :
    (buildStoredAugmentedDepth F).cost≤13*(k+1)+9 := by
  have h := generateStoredScalars_cost .word 0 (k+1) (augmentedDepthWord F) 4
    (augmentedDepthWord_cost F)
  unfold buildStoredAugmentedDepth
  simp only [Comp.bindCertified_cost,Comp.bind_cost',Comp.emit_val,Comp.emit_cost,Fin.cast_refl]
  change 1+(1+(generateStoredScalars .word 0 (k+1) (augmentedDepthWord F)).cost)≤_
  omega
end SSSP.Primitives
