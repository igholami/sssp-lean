import SSSP.Primitives.ForestLeafExpansionHeights

/-! Correctness of actual copied expansion heights, including root overwrites. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k : ℕ} (base : RootedForest n) (inner : RootedForest k)
  (owner : Fin k → Fin n) (height : Fin k → ℝ) (global : Fin n → ℝ)

 theorem buildExpansionHeights_base_untouched (v : Fin n)
    (h : ∀r,inner.parent r=none → owner r≠v) :
    (buildExpansionHeights inner owner height global).val (Fin.castAdd k v)=global v := by
  simp only [buildExpansionHeights,Comp.bind_val',buildDependentTable_val,readExpansionHeight_base]
  exact scanExpansionRootHeights_untouched inner owner height _ global v (fun r _ hr => h r hr)

 theorem buildExpandedForest_parent
    (howner : ∀v p,inner.parent v=some p → owner p=owner v) (v : Fin (n+k)) :
    (buildExpandedForest base inner owner howner).val.parent v=(expandedNodeSpec base inner owner v).1 := by
  simp only [buildExpandedForest,buildDependentTable_val,readExpandedNode_val]

 theorem buildExpansionHeights_parent_monotone
    (howner : ∀v p,inner.parent v=some p → owner p=owner v)
    (hinj : ∀u v,inner.parent u=none → inner.parent v=none → owner u=owner v → u=v)
    (hleaf : ∀r q,inner.parent r=none → base.parent q≠some (owner r))
    (hbase : ∀u p,base.parent u=some p → global u≤global p)
    (hinner : ∀u p,inner.parent u=some p → height u≤height p)
    (hattach : ∀r p,inner.parent r=none → base.parent (owner r)=some p → height r≤global p)
    (v p : Fin (n+k))
    (hp : (buildExpandedForest base inner owner howner).val.parent v=some p) :
    (buildExpansionHeights inner owner height global).val v≤
      (buildExpansionHeights inner owner height global).val p := by
  rw [buildExpandedForest_parent] at hp
  by_cases hv : v.val<n
  · let u : Fin n := ⟨v.val,hv⟩
    have he : v=Fin.castAdd k u := Fin.ext rfl
    rw [he] at hp ⊢
    rw [expandedNodeSpec_base] at hp
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [buildExpansionHeights_base_untouched inner owner height global q (by
      intro r hr heq
      exact hleaf r u hr (hq.trans (congrArg some heq.symm)))]
    by_cases hr : ∃r,inner.parent r=none ∧ owner r=u
    · obtain ⟨r,hr,ho⟩ := hr
      have hl := buildExpansionHeights_local inner owner height hinj global r
      simp only [expandedLocalImage,hr,ho] at hl
      rw [hl]
      exact hattach r q hr (by simpa only [ho] using hq)
    · rw [buildExpansionHeights_base_untouched inner owner height global u (by
        intro r hroot heq
        exact hr ⟨r,hroot,heq⟩)]
      exact hbase u q hq
  · let u : Fin k := ⟨v.val-n,by omega⟩
    have he : v=Fin.natAdd n u := Fin.ext (by simp only [Fin.val_natAdd]; dsimp only [u]; omega)
    rw [he] at hp ⊢
    rw [expandedNodeSpec_fresh] at hp
    cases hparent : inner.parent u with
    | none => simp only [hparent,reduceCtorEq] at hp
    | some q =>
      simp only [hparent,Option.some.injEq] at hp
      rw [←hp,buildExpansionHeights_local inner owner height hinj global q]
      have hl := buildExpansionHeights_local inner owner height hinj global u
      simp only [expandedLocalImage,hparent] at hl
      rw [hl]
      exact hinner u q hparent

 theorem buildExpansionHeights_parent_positive
    (howner : ∀v p,inner.parent v=some p → owner p=owner v)
    (hinj : ∀u v,inner.parent u=none → inner.parent v=none → owner u=owner v → u=v)
    (hleaf : ∀r q,inner.parent r=none → base.parent q≠some (owner r))
    (hbase : ∀u p,base.parent u=some p → 0<global p)
    (hinner : ∀u p,inner.parent u=some p → 0<height p)
    (v p : Fin (n+k))
    (hp : (buildExpandedForest base inner owner howner).val.parent v=some p) :
    0<(buildExpansionHeights inner owner height global).val p := by
  rw [buildExpandedForest_parent] at hp
  by_cases hv : v.val<n
  · let u : Fin n := ⟨v.val,hv⟩
    have he : v=Fin.castAdd k u := Fin.ext rfl
    rw [he,expandedNodeSpec_base] at hp
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [buildExpansionHeights_base_untouched inner owner height global q (by
      intro r hr heq
      exact hleaf r u hr (hq.trans (congrArg some heq.symm)))]
    exact hbase u q hq
  · let u : Fin k := ⟨v.val-n,by omega⟩
    have he : v=Fin.natAdd n u := Fin.ext (by simp only [Fin.val_natAdd];dsimp only [u];omega)
    rw [he,expandedNodeSpec_fresh] at hp
    cases hparent : inner.parent u with
    | none => simp only [hparent,reduceCtorEq] at hp
    | some q =>
      simp only [hparent,Option.some.injEq] at hp
      rw [←hp,buildExpansionHeights_local inner owner height hinj global q]
      exact hinner u q hparent

end SSSP.Primitives
