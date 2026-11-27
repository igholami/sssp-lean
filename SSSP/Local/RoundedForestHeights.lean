import SSSP.Local.RecordedForestGrid

/-! Actual grid-base height arrays for the returned reconstruction forest. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem RecordedJoinForest.height_nonnegative {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0≤r.2.2) : ∀u,0≤source.merges.height u := by
  intro u
  rw [source.merges_eq]
  let sorted := (sortLocalJoinRecords source.records).val
  have hs : ∀r∈sorted,0≤r.2.2 := fun r hr=>hn r
    ((SSSP.Routing.mergeSortComp_perm (fun r : LocalJoinRecord n=>r.2.2) source.records).mem_iff.mp hr)
  exact buildKruskalMerges_height_nonneg (buildEnumeratedKruskalLeaves sorted).val (enumerateKruskalEvents sorted).val
    (enumerateKruskalEvents_nonneg sorted hs) u

 theorem GriddedJoinForest.class_sound {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u) (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (i : ℕ) (hi : source.classes u=some i) :
    ∃hb : i<source.grid.len,source.grid.base ⟨i,hb⟩≤source.source.merges.height u ∧
      source.source.merges.height u<2*source.grid.base ⟨i,hb⟩ := by
  by_cases hp : 0<source.source.merges.height u
  · obtain ⟨j,hj,hlo,hhi⟩ := source.positive_class u hp
    have he : j.val=i := Option.some.inj (hj.symm.trans hi)
    subst i
    exact ⟨j.isLt,hlo,hhi⟩
  · have hz : source.source.merges.height u=0 := le_antisymm (not_lt.mp hp) (hn u)
    rw [source.zero_none u hz] at hi
    cases hi

noncomputable def roundedForestHeight {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) : ℝ :=
  match hi : source.classes u with
  | none => 0
  | some i => source.grid.base ⟨i,(source.class_sound hn u i hi).choose⟩

 theorem roundedForestHeight_nonnegative {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) :
    0≤roundedForestHeight source hn u := by
  unfold roundedForestHeight
  split
  · exact le_rfl
  · exact le_of_lt (source.grid.base_pos _)

 theorem roundedForestHeight_of_class {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (i : Fin source.grid.len) (hi : source.classes u=some i.val) :
    roundedForestHeight source hn u=source.grid.base i := by
  unfold roundedForestHeight
  split
  · rename_i hnone
    rw [hi] at hnone
    cases hnone
  · rename_i j hj
    have he : j=i.val := Option.some.inj (hj.symm.trans hi)
    subst j
    rfl

 theorem roundedForestHeight_of_none {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hi : source.classes u=none) : roundedForestHeight source hn u=0 := by
  unfold roundedForestHeight
  split
  · rfl
  · rename_i i hs
    rw [hi] at hs
    cases hs

 theorem roundedForestHeight_class_eq {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u v : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (he : source.classes u=source.classes v) :
    roundedForestHeight source hn u=roundedForestHeight source hn v := by
  cases hu : source.classes u with
  | none =>
    rw [roundedForestHeight_of_none source hn u hu,roundedForestHeight_of_none source hn v (he.symm.trans hu)]
  | some i =>
    have hv : source.classes v=some i := he.symm.trans hu
    obtain ⟨hb,_,_⟩ := source.class_sound hn u i hu
    rw [roundedForestHeight_of_class source hn u ⟨i,hb⟩ hu,
      roundedForestHeight_of_class source hn v ⟨i,hb⟩ hv]

 theorem roundedForestHeight_bounds {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hp : 0<source.source.merges.height u) :
    0<roundedForestHeight source hn u ∧
      roundedForestHeight source hn u≤source.source.merges.height u ∧
      source.source.merges.height u<2*roundedForestHeight source hn u := by
  obtain ⟨i,hi,hlo,hhi⟩ := source.positive_class u hp
  rw [roundedForestHeight_of_class source hn u i hi]
  exact ⟨source.grid.base_pos i,hlo,hhi⟩

 theorem roundedForestHeight_zero {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hz : source.source.merges.height u=0) : roundedForestHeight source hn u=0 := by
  unfold roundedForestHeight
  split
  · rfl
  · rename_i i hi
    rw [source.zero_none u hz] at hi
    cases hi

 theorem roundedForestHeight_mono {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u v : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (huv : source.source.merges.height u≤source.source.merges.height v) :
    roundedForestHeight source hn u≤roundedForestHeight source hn v := by
  by_cases hp : 0<source.source.merges.height u
  · have hq : 0<source.source.merges.height v := lt_of_lt_of_le hp huv
    obtain ⟨i,hi,hilo,hihi⟩ := source.positive_class u hp
    obtain ⟨j,hj,hjlo,hjhi⟩ := source.positive_class v hq
    have hij := source.grid.class_mono hilo hihi hjlo hjhi huv
    rw [roundedForestHeight_of_class source hn u i hi,roundedForestHeight_of_class source hn v j hj]
    by_cases he : i=j
    · subst j; exact le_rfl
    · have hlt : i.val<j.val := by
        have hne : i.val≠j.val := fun h=>he (Fin.ext h)
        omega
      have hstep := source.grid.base_strictMono hlt
      have hpos := source.grid.base_pos i
      linarith
  · have hz : source.source.merges.height u=0 := le_antisymm (not_lt.mp hp) (hn u)
    rw [roundedForestHeight_zero source hn u hz]
    exact roundedForestHeight_nonnegative source hn v

noncomputable def readRoundedForestHeight {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) : Comp ℝ :=
  let reading := Comp.emit .arrayRead (source.classes u)
  let branch := Comp.emit .branch reading.val
  let run := match hi : branch.val with
    | none => Comp.emit .realZero (0 : ℝ)
    | some i => Comp.emit .arrayRead (source.grid.base ⟨i,(source.class_sound hn u i hi).choose⟩)
  ⟨run.val,reading.trace++branch.trace++run.trace⟩

@[simp] theorem readRoundedForestHeight_val {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) :
    (readRoundedForestHeight source hn u).val=roundedForestHeight source hn u := by
  unfold readRoundedForestHeight roundedForestHeight
  simp only [Comp.emit_val]
  split <;> rfl

 theorem readRoundedForestHeight_cost {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) :
    (readRoundedForestHeight source hn u).cost=3 := by
  unfold readRoundedForestHeight
  simp only [Comp.emit_val]
  split <;> rfl

noncomputable def copyRoundedForestHeights {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u) :
    List (Fin (n+(sortLocalJoinRecords source.source.records).val.length)) →
    (Fin (n+(sortLocalJoinRecords source.source.records).val.length) → ℝ) →
    Comp (Fin (n+(sortLocalJoinRecords source.source.records).val.length) → ℝ)
  | [],out => Comp.pure out
  | u::rest,out => Comp.bind (readRoundedForestHeight source hn u) fun value =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out u value))
        (copyRoundedForestHeights source hn rest)

 theorem copyRoundedForestHeights_val {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (nodes : List (Fin (n+(sortLocalJoinRecords source.source.records).val.length)))
    (out : Fin (n+(sortLocalJoinRecords source.source.records).val.length) → ℝ)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) :
    (copyRoundedForestHeights source hn nodes out).val u=
      if u∈nodes then roundedForestHeight source hn u else out u := by
  induction nodes generalizing out with
  | nil => simp [copyRoundedForestHeights]
  | cons v rest ih =>
    simp only [copyRoundedForestHeights,Comp.bind_val',readRoundedForestHeight_val,Comp.emit_val,ih]
    by_cases hm : u∈rest
    · simp [hm]
    · by_cases he : u=v
      · subst v; simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

 theorem copyRoundedForestHeights_cost {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (nodes : List (Fin (n+(sortLocalJoinRecords source.source.records).val.length)))
    (out : Fin (n+(sortLocalJoinRecords source.source.records).val.length) → ℝ) :
    (copyRoundedForestHeights source hn nodes out).cost=4*nodes.length := by
  induction nodes generalizing out with
  | nil => rfl
  | cons u rest ih => simp [copyRoundedForestHeights,Comp.bind_cost',readRoundedForestHeight_cost,Comp.emit_cost,ih]; omega

noncomputable def buildRoundedForestHeights {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u) :
    Comp {height : Fin (n+(sortLocalJoinRecords source.source.records).val.length) → ℝ //
      ∀u,height u=roundedForestHeight source hn u} :=
  let size := n+(sortLocalJoinRecords source.source.records).val.length
  let initial := Comp.emitN .arrayWrite size (fun _=>0)
  let run := copyRoundedForestHeights source hn (List.finRange size) initial.val
  ⟨⟨run.val,by intro u; rw [copyRoundedForestHeights_val]; exact if_pos (List.mem_finRange u)⟩,
    initial.trace++run.trace⟩

 theorem buildRoundedForestHeights_cost {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u) :
    (buildRoundedForestHeights source hn).cost=5*(n+(sortLocalJoinRecords source.source.records).val.length) := by
  simp only [buildRoundedForestHeights,Comp.cost,List.length_append]
  change (Comp.emitN .arrayWrite _ _).cost+(copyRoundedForestHeights source hn _ _).cost=_
  rw [Comp.emitN_cost,copyRoundedForestHeights_cost,List.length_finRange]
  omega

end SSSP.Local
