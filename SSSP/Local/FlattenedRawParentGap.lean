import SSSP.Local.FlattenedPositiveParents

/-! A retained nonterminal is the highest node of its raw grid class. Its next
raw parent therefore has strictly larger raw height. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem gridHeight_of_none {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hu : source.classes u=none) : source.source.merges.height u=0 := by
  by_cases hp : 0<source.source.merges.height u
  · obtain ⟨i,hi,_,_⟩ := source.positive_class u hp
    rw [hu] at hi
    cases hi
  · exact le_antisymm (not_lt.mp hp) (hn u)

 theorem flattened_raw_parent_gap {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0≤r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (u p : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hkeep : flat.keep u=true) (ht : flat.terminalFlags u=false)
    (hp : source.source.forest.parent u=some p) : source.source.merges.height u<source.source.merges.height p := by
  have hmark := (flat.keep_eq u).symm.trans hkeep
  have hne : source.classes u≠source.classes p := by
    simpa only [forestClassKeep,ht,Bool.false_eq_true,ite_false,hp,decide_eq_true_eq] using hmark
  have hheight := source.source.height_parent hn u p hp
  cases hu : source.classes u with
  | none=>
    have hzero := gridHeight_of_none source (source.source.height_nonnegative hn) u hu
    cases hj : source.classes p with
    | none=>exact False.elim (hne (hu.trans hj.symm))
    | some j=>
      obtain ⟨hb,hlo,hhi⟩ := source.class_sound (source.source.height_nonnegative hn) p j hj
      have hpos := source.grid.base_pos ⟨j,hb⟩
      linarith
  | some i=>
    obtain ⟨hib,hilo,hihi⟩ := source.class_sound (source.source.height_nonnegative hn) u i hu
    cases hj : source.classes p with
    | none=>
      have hzero := gridHeight_of_none source (source.source.height_nonnegative hn) p hj
      have hpos := source.grid.base_pos ⟨i,hib⟩
      linarith
    | some j=>
      obtain ⟨hjb,hjlo,hjhi⟩ := source.class_sound (source.source.height_nonnegative hn) p j hj
      have hle : i≤j := source.grid.class_mono hilo hihi hjlo hjhi hheight
      have hij : i<j := by
        have hijne : i≠j := fun h=>hne (hu.trans ((congrArg some h).trans hj.symm))
        omega
      have hgap := source.grid.base_strictMono (i:=⟨i,hib⟩) (j:=⟨j,hjb⟩) hij
      linarith
end SSSP.Local
